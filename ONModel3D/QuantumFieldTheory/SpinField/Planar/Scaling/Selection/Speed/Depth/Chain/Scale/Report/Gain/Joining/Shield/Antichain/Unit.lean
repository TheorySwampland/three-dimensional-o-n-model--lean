module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Pending

/-! Every partial reading remains a contraction for arbitrary signed tests, including the tests in the finite-cylinder limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] (q : Law B) (K : Rules B m) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ)

variable {j : ℕ} {V Y : Finset Site}
theorem waiting_abs (hg : ∀ x, |g x| ≤ 1) (j : ℕ)
    (z : ↥L.nodes → B) (x : ↥V → B) : |waiting q K ha g j z x| ≤ 1 := by
  let p := chain q K L
  let w := overwrite j z x
  let S := future A j
  have h (y : ↥L.nodes → B) : 0 ≤ ∏ i, p.slot () w S y i :=
    prod_nonneg fun _ _ => ite_nonneg (Law.positive ..).le (ite_nonneg zero_le_one le_rfl)
  change |p.eval () w S (g ∘ stops A ha)| ≤ 1
  refine (abs_sum_le_sum_abs ..).trans (le_trans (b := p.eval () w S (fun _ => 1))
    (sum_le_sum fun y _ => ?_) (p.eval_one _ _ _).le)
  rw [abs_mul,abs_of_nonneg (h y)]
  exact mul_le_mul_of_nonneg_left (hg _) (h y)

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
