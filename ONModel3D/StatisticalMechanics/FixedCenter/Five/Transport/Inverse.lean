module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Recovery
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Derivative
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The endpoint recovery matrices and their almost sure invertibility. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ → ℝ} {s : ℝ}
  {g : (ι → ℝ) → ι → ℝ} {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

/-- Derivative of a translation by the recovered displacement. -/
def recoveryMatrix (a : E) (D : Matrix ι ι ℝ) (r : ℝ) : Matrix ι ι ℝ :=
  1 + r • (diagonal (fun i => (a i)⁻¹) * D)

theorem ExtendsSpeed.deriv_recover (h : ExtendsSpeed π c s g) (hc : Smooth c)
    {z : P} (hz : z ∈ π.support) (hg : DifferentiableAt ℝ g (point s z)) (r : ℝ) :
    HasFDerivAt (hc.recover r g)
      (linear (recoveryMatrix (weight c z) (jac g (point s z)) r)) (point s z) := by
  refine hasFDerivAt_pi'.mpr fun i => ?_
  have hi : HasDerivAt hc.inv (weight c z i)⁻¹ (g (point s z) i) := by
    rw [h.eq z hz]
    exact (hc.hasStrictDerivAt_inv _).hasDerivAt
  have hh := hi.comp_hasFDerivAt (f := fun x => g x i) (point s z) (hasFDerivAt_pi'.mp hg.hasFDerivAt i)
  have hd := (hasFDerivAt_apply (𝕜 := ℝ) i (point s z)).add (hh.const_mul r)
  convert! hd using 1
  ext v
  simp [linear_apply, recoveryMatrix, add_mulVec, smul_mulVec, ← mulVec_mulVec,
    mulVec_diagonal, jac_mulVec]

/-- Singular points have null image. Apply this to the position-to-endpoint
map, whose values have an absolutely continuous law. -/
theorem ae_isUnit_det_of_recovery {R : E → E} {f p : P → E} (hp : Measurable p)
    (hac : π.map p ≪ volume) (he : ∀ z ∈ π.support, R (f z) = p z)
    (hd : ∀ᵐ z ∂π, DifferentiableAt ℝ R (f z)) :
    ∀ᵐ z ∂π, IsUnit (jac R (f z)).det := by
  let B := {x | DifferentiableAt ℝ R x ∧ (fderiv ℝ R x).det = 0}
  have hB : volume (R '' B) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fderiv ℝ R) (fun x hx => hx.1.hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx.2)
  have hx : ∀ᵐ w ∂π.map p, w ∉ R '' B := compl_mem_ae_iff.mpr (hac hB)
  filter_upwards [hd, ae_of_ae_map hp.aemeasurable hx, Measure.support_mem_ae] with z hz hn hs
  rw [det_jac, isUnit_iff_ne_zero]
  intro hzero
  exact hn ⟨f z, ⟨hz, hzero⟩, he z hs⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
