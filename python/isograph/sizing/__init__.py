"""Work-factor estimates, packing budgets, and channel bounds."""

from .dumer import bsc_sphere_packing_failure, dumer_isd_bitops, gallager_max_ber
from .packing import elias_fano_packed_sizes, packed_sizes, projected_ber
from .peeling import kikuchi_nc_work, peeling_isd_bitops, peeling_modes_bitops
from .sparse_h import sparse_h_isd_estimate

__all__ = [
    "bsc_sphere_packing_failure", "dumer_isd_bitops", "elias_fano_packed_sizes",
    "gallager_max_ber", "kikuchi_nc_work", "packed_sizes", "peeling_isd_bitops",
    "peeling_modes_bitops", "projected_ber", "sparse_h_isd_estimate",
]
