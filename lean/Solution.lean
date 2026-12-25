import SatiatingFairness

/-!
# Public Verification Surface: Compatibility of PROP1, MEF1, and PO for Satiating Submodular Goods

This module re-exports the 15 headline theorems proved in `SatiatingFairness` over an arbitrary
linearly ordered field `K` (non-vacuously instantiated with `Rat`) using pure Lean 4.36.0
(`Init` only, zero external packages, zero `sorry`, zero custom axioms, zero `native_decide`).
-/

namespace Solution

export SatiatingFairness (
  LinearOrderedField
  Bundle
  Valuation
  Allocation
  IsSubmodular
  IsSatiatingSubmodular
  IsMonotone
  IsMNW
  agentSetCard
  IsFeasiblePosSet
  IsTEACAlg1MNW
  IsPO
  IsMEF1
  IsPROP1
  IsEF1
  graphEdges
  numEdges
  cutVal
  restrictVertex
  vMaxCut
  exists_mnw
  mnw_is_po
  mnw_is_mef1
  mef1_implies_prop1
  mnw_is_prop1_sharp
  mnw_is_prop1
  exists_prop1_mef1_po
  monotoneClosureMC_spec
  monotone_closure_breaks_submodularity
  signed_submodular_breaks_mnw_prop1_mef1
  unconstrained_signed_submodular_no_prop1
  mnw_satiating_breaks_ef1
  teac_algorithm1_fails_po_satiating
  teac_ratio_step_fails_satiating
  prop1_po_recovers_max_cut
)

end Solution
