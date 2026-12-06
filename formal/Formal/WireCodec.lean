module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Prod.Lex.Basic

public section

namespace Isograph

theorem binom2_eq_choose (x : ℕ) : x * (x - 1) / 2 = x.choose 2 :=
  (Nat.choose_two_right x).symm

theorem binom3_eq_choose (x : ℕ) : x * (x - 1) * (x - 2) / 6 = x.choose 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose x 3
  rw [Nat.descFactorial_succ x 2, Nat.descFactorial_succ x 1, Nat.descFactorial_one] at h
  change (x - 2) * ((x - 1) * x) = 6 * x.choose 3 at h
  rw [show x * (x - 1) * (x - 2) = (x - 2) * ((x - 1) * x) by ac_rfl, h]
  omega

@[expose] def StrictTriple (n : ℕ) :=
  { t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

open Prod.Lex in
@[expose] def tripleKey {n : ℕ} (t : StrictTriple n) : Fin n ×ₗ (Fin n ×ₗ Fin n) :=
  toLex (t.val.1, toLex t.val.2)

instance {n : ℕ} : LinearOrder (StrictTriple n) :=
  LinearOrder.lift' tripleKey (fun _ _ h => Subtype.ext h)

@[expose] def lexRank (n : ℕ) (t : StrictTriple n) : ℕ :=
  n.choose 3 - 1 -
    ((n - 1 - t.val.1.val).choose 3 + (n - 1 - t.val.2.1.val).choose 2 +
      (n - 1 - t.val.2.2.val))

private theorem choose2_succ (b : ℕ) : (b + 1).choose 2 = b.choose 2 + b := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_comm]

private theorem choose3_succ (a : ℕ) : (a + 1).choose 3 = a.choose 3 + a.choose 2 := by
  rw [Nat.choose_succ_succ', Nat.add_comm]

private theorem dual_lt_next {a b c : ℕ} (hba : b < a) (hcb : c < b) :
    a.choose 3 + b.choose 2 + c < (a + 1).choose 3 := by
  have h := Nat.choose_le_choose 2 (show b + 1 ≤ a by omega)
  rw [choose2_succ] at h
  rw [choose3_succ]
  omega

private theorem reflected_order {n : ℕ} (t : StrictTriple n) :
    n - 1 - t.val.2.1.val < n - 1 - t.val.1.val ∧
    n - 1 - t.val.2.2.val < n - 1 - t.val.2.1.val := by
  have h₁ : t.val.1.val < t.val.2.1.val := t.property.1
  have h₂ : t.val.2.1.val < t.val.2.2.val := t.property.2
  have h₃ := t.val.2.2.isLt
  omega

private theorem dual_lt_universe {n : ℕ} (t : StrictTriple n) :
    (n - 1 - t.val.1.val).choose 3 + (n - 1 - t.val.2.1.val).choose 2 +
      (n - 1 - t.val.2.2.val) < n.choose 3 := by
  have hn := t.val.1.isLt
  have h := Nat.choose_le_choose 3 (show (n - 1 - t.val.1.val) + 1 ≤ n by omega)
  exact (dual_lt_next (reflected_order t).1 (reflected_order t).2).trans_le h

theorem lexRank_lt {n : ℕ} (t : StrictTriple n) : lexRank n t < n.choose 3 := by
  have h := dual_lt_universe t
  unfold lexRank
  omega

theorem lexRank_strictMono (n : ℕ) : StrictMono (lexRank n) := by
  intro s t hst
  change tripleKey s < tripleKey t at hst
  have hs := dual_lt_universe s
  have ht := dual_lt_universe t
  obtain ⟨hba, hcb⟩ := reflected_order t
  simp only [tripleKey, Prod.Lex.toLex_lt_toLex] at hst
  dsimp [lexRank]
  rcases hst with h₀ | ⟨h₀, h₁ | ⟨h₁, h₂⟩⟩
  · have hh : t.val.1.val + 1 ≤ n := t.val.1.isLt
    have he : s.val.1.val < t.val.1.val := h₀
    have h := (dual_lt_next hba hcb).trans_le
      (Nat.choose_le_choose 3 (show n - 1 - t.val.1.val + 1 ≤ n - 1 - s.val.1.val by omega))
    omega
  · have hh := t.val.2.1.isLt
    have he : s.val.2.1.val < t.val.2.1.val := h₁
    have h := Nat.choose_le_choose 2
      (show n - 1 - t.val.2.1.val + 1 ≤ n - 1 - s.val.2.1.val by omega)
    rw [choose2_succ] at h
    have hv := congrArg Fin.val h₀
    rw [hv] at hs ⊢
    omega
  · have hh := t.val.2.2.isLt
    have he : s.val.2.2.val < t.val.2.2.val := h₂
    have h₀ := congrArg Fin.val h₀
    have h₁ := congrArg Fin.val h₁
    rw [h₀, h₁] at hs ⊢
    omega

/-- Upper-midpoint binary search used by the wire decoder. -/
private def largestAtMost (comb : ℕ → ℕ) (target lo hi : ℕ) : ℕ :=
  if lo < hi then
    let mid := lo + (hi - lo + 1) / 2
    if comb mid ≤ target then largestAtMost comb target mid hi
    else largestAtMost comb target lo (mid - 1)
  else lo
termination_by hi - lo
decreasing_by all_goals omega

private theorem largestAtMost_spec (comb : ℕ → ℕ) (hmono : Monotone comb)
    (target lo hi : ℕ) (hlo : lo ≤ hi) (hfit : comb lo ≤ target) :
    let r := largestAtMost comb target lo hi
    lo ≤ r ∧ r ≤ hi ∧ comb r ≤ target ∧ ∀ j, r < j → j ≤ hi → target < comb j := by
  rw [largestAtMost]
  split
  · rename_i hlt
    dsimp only
    let mid := lo + (hi - lo + 1) / 2
    by_cases hf : comb mid ≤ target
    · rw [ite_eq_left (show comb (lo + (hi - lo + 1) / 2) ≤ target from hf)]
      obtain ⟨hr₀, hr₁, hr₂, hr₃⟩ :=
        largestAtMost_spec comb hmono target mid hi (by dsimp [mid]; omega) hf
      exact ⟨le_trans (by dsimp [mid]; omega) hr₀, hr₁, hr₂, hr₃⟩
    · rw [ite_eq_right (show ¬ comb (lo + (hi - lo + 1) / 2) ≤ target from hf)]
      obtain ⟨hr₀, hr₁, hr₂, hr₃⟩ :=
        largestAtMost_spec comb hmono target lo (mid - 1) (by dsimp [mid]; omega) hfit
      refine ⟨hr₀, le_trans hr₁ (by dsimp [mid]; omega), hr₂, ?_⟩
      intro j hrj hj
      by_cases hjm : j ≤ mid - 1
      · exact hr₃ j hrj hjm
      · exact (lt_of_not_ge hf).trans_le (hmono (by dsimp [mid] at *; omega))
  · exact ⟨le_rfl, hlo, hfit, fun _ _ _ => by omega⟩
termination_by hi - lo
decreasing_by all_goals omega

private def decodeDual (n d : ℕ) (hd : d < n.choose 3) :
    {t : StrictTriple n // lexRank n t = n.choose 3 - 1 - d} := by
  have hn : 3 ≤ n := by
    by_contra! h
    have hz := Nat.choose_eq_zero_of_lt h
    omega
  let a := largestAtMost (·.choose 3) d 2 (n - 1)
  obtain ⟨ha₂, han, ha, hamax⟩ :=
    largestAtMost_spec (·.choose 3) (Nat.choose_mono 3) d 2 (n - 1) (by omega) (by simp)
  change 2 ≤ a at ha₂
  change a ≤ n - 1 at han
  change a.choose 3 ≤ d at ha
  have ha' : d < (a + 1).choose 3 := by
    by_cases h : a + 1 ≤ n - 1
    · exact hamax (a + 1) (by change a < a + 1; omega) h
    · rwa [show a + 1 = n by omega]
  let rem₁ := d - a.choose 3
  have hrem₁ : rem₁ < a.choose 2 := by
    rw [choose3_succ] at ha'
    dsimp [rem₁]
    omega
  let b := largestAtMost (·.choose 2) rem₁ 1 (a - 1)
  obtain ⟨hb₁, hba, hb, hbmax⟩ :=
    largestAtMost_spec (·.choose 2) (Nat.choose_mono 2) rem₁ 1 (a - 1) (by omega) (by simp)
  change 1 ≤ b at hb₁
  change b ≤ a - 1 at hba
  change b.choose 2 ≤ rem₁ at hb
  have hb' : rem₁ < (b + 1).choose 2 := by
    by_cases h : b + 1 ≤ a - 1
    · exact hbmax (b + 1) (by change b < b + 1; omega) h
    · rwa [show b + 1 = a by omega]
  let c := rem₁ - b.choose 2
  have hcb : c < b := by
    rw [choose2_succ] at hb'
    dsimp [c]
    omega
  let t : StrictTriple n :=
    ⟨(⟨n - 1 - a, by omega⟩, ⟨n - 1 - b, by omega⟩, ⟨n - 1 - c, by omega⟩),
      by change n - 1 - a < n - 1 - b ∧ n - 1 - b < n - 1 - c; omega⟩
  refine ⟨t, ?_⟩
  change n.choose 3 - 1 - ((n - 1 - (n - 1 - a)).choose 3 +
    (n - 1 - (n - 1 - b)).choose 2 + (n - 1 - (n - 1 - c))) = n.choose 3 - 1 - d
  rw [show n - 1 - (n - 1 - a) = a by omega,
    show n - 1 - (n - 1 - b) = b by omega, show n - 1 - (n - 1 - c) = c by omega]
  have hrem₁_eq : rem₁ = d - a.choose 3 := rfl
  have hc_eq : c = rem₁ - b.choose 2 := rfl
  omega

def lexUnrank (n : ℕ) (r : Fin (n.choose 3)) : StrictTriple n :=
  (decodeDual n (n.choose 3 - 1 - r.val) (by have := r.isLt; omega)).val

theorem lexRank_lexUnrank (n : ℕ) (r : Fin (n.choose 3)) :
    lexRank n (lexUnrank n r) = r.val := by
  unfold lexUnrank
  rw [(decodeDual _ _ _).property]
  have := r.isLt
  omega

def lexRankEquiv (n : ℕ) : StrictTriple n ≃ Fin (n.choose 3) where
  toFun t := ⟨lexRank n t, lexRank_lt t⟩
  invFun := lexUnrank n
  left_inv t := (lexRank_strictMono n).injective (lexRank_lexUnrank n ⟨lexRank n t, lexRank_lt t⟩)
  right_inv r := Fin.ext (lexRank_lexUnrank n r)

@[expose] def efPos {m : ℕ} (lowBits : ℕ) (r : Fin m → ℕ) (i : Fin m) : ℕ :=
  r i / 2 ^ lowBits + i.val

theorem efPos_strictMono {m : ℕ} (lowBits : ℕ) {r : Fin m → ℕ} (hr : Monotone r) :
    StrictMono (efPos lowBits r) := by
  intro i j hij
  exact Nat.add_lt_add_of_le_of_lt (Nat.div_le_div_right (hr hij.le)) hij

theorem eliasFano_injective {m : ℕ} (lowBits : ℕ) :
    Function.Injective (fun r : Fin m → ℕ => ((fun i => r i % 2 ^ lowBits), efPos lowBits r)) := by
  intro r s h
  funext i
  have hlow := congrFun (congrArg Prod.fst h) i
  change r i % 2 ^ lowBits = s i % 2 ^ lowBits at hlow
  have hhigh := congrFun (congrArg Prod.snd h) i
  change r i / 2 ^ lowBits + i.val = s i / 2 ^ lowBits + i.val at hhigh
  have hdiv := Nat.add_right_cancel hhigh
  calc
    r i = r i % 2 ^ lowBits + 2 ^ lowBits * (r i / 2 ^ lowBits) := (Nat.mod_add_div _ _).symm
    _ = s i % 2 ^ lowBits + 2 ^ lowBits * (s i / 2 ^ lowBits) := by rw [hlow, hdiv]
    _ = s i := Nat.mod_add_div _ _

end Isograph




