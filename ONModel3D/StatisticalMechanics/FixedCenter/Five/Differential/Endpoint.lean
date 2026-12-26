module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Density
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Boundary
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Support
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Integration by parts at one endpoint of the plan. The absolutely
continuous part of the coordinate derivative is read from the full Jacobian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open MeasureTheory Function Set Transport Heat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
  {μ : Measure (ι → ℝ)} {p : (ι → ℝ) → ℝ}
  {S T : (ι → ℝ) → (ι → ℝ)} {r R : ℝ → ℝ} {L : ℝ}
local notation "E" => (ι → ℝ)

theorem coordinate_derivative {x : E} (hx : DifferentiableAt ℝ T x) (i : ι) :
    HasDerivAt (fun t => T (update x i t) i) (jac T x i i) (x i) :=
  hasDerivAt_pi.mp (hx.hasFDerivAt.comp_hasDerivAt_of_eq (x i)
    (hasDerivAt_update x i (x i)) (update_eq_self _ _).symm) i

theorem flux_derivative (hs : LogSlope d p S) (hr : Response r R L) (i : ι)
    {x : E} (hx : x ∈ Icc 0 d) (hi : x i ∈ Ioo 0 (d i)) (ht : DifferentiableAt ℝ T x) :
    HasDerivAt (fun t => flux p T r i (update x i t)) (p x * change S T r R i x) (x i) := by
  have h1 := (hs.deriv x hx i).hasDerivAt (Icc_mem_nhds hi.1 hi.2)
  have h2 := (hasDerivAt_id' (x i)).fun_sub (coordinate_derivative ht i)
  have h3 := (hr.deriv (x i - T x i)).comp_of_eq (x i) h2 (by rw [update_eq_self])
  simp only [flux, update_self]
  refine (h1.mul h3).congr_deriv ?_
  simp only [comp_apply, update_eq_self, change]
  ring

theorem measurable_change (hs : LogSlope d p S) (hT : Endpoint (Icc 0 d) T)
    (hr : Response r R L) (i : ι) :
    AEStronglyMeasurable (change S T r R i) (volume.restrict (Icc 0 d)) := by
  have h1 := (measurable_pi_apply i).sub ((measurable_pi_apply i).comp hT.measurable)
  have h2 : ContinuousOn (fun x => S x i) (Icc 0 d) := (continuous_apply i).comp_continuousOn hs.cont
  have h3 : Measurable (fun x => jac T x i i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply i).comp (measurable_jac T))
  exact (((hr.continuous.measurable.comp h1).aestronglyMeasurable).mul
    (h2.aestronglyMeasurable measurableSet_Icc)).add
      (((hr.cont.measurable.comp h1).mul (measurable_const.sub h3)).aestronglyMeasurable)

theorem integral_change (hd : ∀ j, 0 < d j) (hp : HasDensity (Icc 0 d) p μ)
    (hs : LogSlope d p S) (hT : Endpoint (Icc 0 d) T) (hr : Response r R L)
    (hD : ∀ᵐ x ∂μ, DifferentiableAt ℝ T x) (i : ι) :
    Integrable (change S T r R i) μ ∧ 0 ≤ ∫ x, change S T r R i x ∂μ := by
  obtain ⟨M, hM, hf⟩ := flux_increment hp hs hT hr i
  rw [integrable_density_iff hp, integral_eq_density measurableSet_Icc hp]
  refine box_derivative hd hM
    ((hp.continuousOn.aestronglyMeasurable measurableSet_Icc).mul (measurable_change hs hT hr i))
    hf (flux_boundary hd hp hT hr i) ?_
  refine (hp.restrict_absolutelyContinuous measurableSet_Icc).ae_le ?_
  filter_upwards [hp.ae_mem measurableSet_Icc, ae_inside hp i, hD] with x hx hi ht
  exact flux_derivative hs hr i hx hi ht

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
