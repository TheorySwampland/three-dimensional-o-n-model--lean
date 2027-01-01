module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Projection
import Mathlib.Tactic.Linarith

/-! Apply the first descendant Gram inequality to the lower row.
No decomposition into irreducible angular summands is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved

open StressTensor.Unitarity
open StressTensor.Unitarity.Angular (Row e₀ e₁ e₂)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {s : ℝ} {v : E}

theorem bound {d s : ℝ} (hp : A.Positive d) {v : E} (hv : v ≠ 0)
    (hs : 1 ≤ s) (hc : A.C v = (s*(s+1)) • v) : s+1 ≤ d := by
  obtain ⟨w,hw,hn⟩ := lower_nonzero A hv hs hc
  have he := hp (lower A s w)
  rw [lower_eigen A hw,Angular.pair_smul_right,neg_mul,← sub_eq_add_neg,← sub_mul] at he
  have hu : 0 < Angular.pair (lower A s w) (lower A s w) :=
    lt_of_not_ge (fun hh => hn (Angular.pair_zero _ hh))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left he hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved
end
