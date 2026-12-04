"""Pure combinatorial expander PKE over GF(256) with Reed-Solomon decoding."""

import numpy as np
from reedsolo import ReedSolomonError

from .gf256 import gf_inv, gf_matvec_dense, gf_matvec_sparse, gf_mul
from .planting import plant_graph
from ..codecs.rs import rs_decode, rs_encode


def keygen(
    n: int,
    m: int,
    d: int,
    k: int,
    L: int,
    mode: str = "matched_even_cover",
    seed: int = 42,
) -> tuple[dict, dict]:
    """Generate public key (H, U) and private key (V) with zero algebraic wrappers."""
    rng = np.random.default_rng(seed)
    H_cols, H_vals, V_rows, V_vals = plant_graph(n, m, d, k, L, mode=mode, rng=rng)

    if mode == "null_control":
        pk = {"n": n, "m": m, "d": d, "L": L, "H_cols": H_cols, "H_vals": H_vals, "U": None}
        sk = {"V_rows": V_rows, "V_vals": None, "k": k, "mode": mode}
        return pk, sk

    # Verify V @ H == 0 identically over GF(256)
    test_x = rng.integers(0, 256, size=n, dtype=np.uint8)
    Hx_check = gf_matvec_sparse(H_cols, H_vals, test_x)
    for i in range(L):
        dot = int(np.bitwise_xor.reduce(gf_mul(V_vals[i], Hx_check[V_rows[i]])))
        assert dot == 0, f"Kernel check failed on vantage point {i}"

    # Build public message-injection matrix U s.t. V @ U = I_L
    U = rng.integers(0, 256, size=(m, L), dtype=np.uint8)
    for i in range(L):
        S = V_rows[i]
        v_vec = V_vals[i]
        cur = np.bitwise_xor.reduce(gf_mul(v_vec[:, None], U[S]), axis=0)
        target = np.zeros(L, dtype=np.uint8)
        target[i] = 1
        delta = cur ^ target
        U[int(S[0])] ^= gf_mul(delta, np.uint8(gf_inv(int(v_vec[0]))))

    pk = {"n": n, "m": m, "d": d, "L": L, "H_cols": H_cols, "H_vals": H_vals, "U": U}
    sk = {"V_rows": V_rows, "V_vals": V_vals, "k": k, "mode": mode}
    return pk, sk


def encrypt(
    msg_bytes: bytes,
    pk: dict,
    nsym: int,
    noise_rate: float,
    rng: np.random.Generator,
) -> np.ndarray:
    encoded = np.frombuffer(rs_encode(msg_bytes, nsym), dtype=np.uint8)
    assert len(encoded) == pk["L"], f"Encoded length {len(encoded)} != L={pk['L']}"

    x = rng.integers(0, 256, size=pk["n"], dtype=np.uint8)
    Hx = gf_matvec_sparse(pk["H_cols"], pk["H_vals"], x)
    UM = gf_matvec_dense(pk["U"], encoded)

    e = np.zeros(pk["m"], dtype=np.uint8)
    mask = rng.random(pk["m"]) < noise_rate
    e[mask] = rng.integers(1, 256, size=int(mask.sum()), dtype=np.uint8)
    return Hx ^ UM ^ e


def decrypt(ciphertext: np.ndarray, sk: dict, nsym: int) -> tuple[bytes | None, int]:
    y = np.bitwise_xor.reduce(gf_mul(sk["V_vals"], ciphertext[sk["V_rows"]]), axis=1)
    try:
        return rs_decode(bytes(y), nsym)
    except ReedSolomonError:
        return None, -1
