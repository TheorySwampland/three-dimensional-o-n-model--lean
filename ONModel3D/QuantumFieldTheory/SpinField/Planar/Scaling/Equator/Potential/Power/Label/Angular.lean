module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Swap
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! The angular derivative is the measured difference between the
unsmoothed sector mean and its power average. This establishes its
sign without an independent differential inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

variable {Ω : Type*} [MeasurableSpace Ω] {M U : ℝ → ℝ → ℝ → ℝ} {B R p z : ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {x y : Ω → ℝ}

def price (M : ℝ → ℝ → ℝ → ℝ) (p : ℝ) (μ : Measure Ω) (x y : Ω → ℝ) (t z : ℝ) :=
  p * (raw M μ x y t (Real.exp z) - table M p μ x y (t, z))

namespace Label

theorem nonnegative (h : Label M B μ x y R) (hs : Sector M U B) (hp : 0 < p)
    (hz : Real.exp z ≤ B) (t : ℝ) : 0 ≤ price M p μ x y t z := by
  let _ := probability hp
  rw [price, h.swap hp hz t]
  refine mul_nonneg hp.le (sub_nonneg.mpr ?_)
  have hi := (h.joint hp ⟨Real.exp_pos _, hz⟩ t).integral_prod_right
  have hh := integral_mono_ae hi (integrable_const (raw M μ x y t (Real.exp z)))
    ((Power.support p).mono fun w hw => by
      have he := mul_le_of_le_one_right (Real.exp_pos z).le hw.2
      exact h.monotone hs t ⟨mul_pos (Real.exp_pos z) hw.1, he.trans hz⟩
        ⟨Real.exp_pos _, hz⟩ he)
  rw [integral_const, probReal_univ, one_smul] at hh
  exact hh

theorem derivative (h : Label M B μ x y R) (hs : Sector M U B) (hp : 0 < p)
    (hz : Real.exp z < B) (t : ℝ) :
    HasDerivAt (fun v => table M p μ x y (t, v)) (price M p μ x y t z) z := by
  let _ := probability hp
  have hi := (h.joint hp ⟨Real.exp_pos _, hz.le⟩ t).integral_prod_right
  have hd := hasDerivAt_read hp (h.measurable t)
    (h.continuousAt hs t ⟨Real.exp_pos _, hz⟩) hi
  rw [price, h.swap hp hz.le t]
  apply hd.congr_of_eventuallyEq
  filter_upwards [(Real.continuous_exp.continuousAt.eventually (gt_mem_nhds hz))] with v hv
  exact h.swap hp hv.le t

theorem angular (h : Label M B μ x y R) (hs : Sector M U B) (hp : 0 < p)
    (hz : Real.exp z < B) (t : ℝ) (hd : DifferentiableAt ℝ (table M p μ x y) (t, z)) :
    fderiv ℝ (table M p μ x y) (t, z) (0, 1) = price M p μ x y t z := by
  have hh := hd.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z t).prodMk (hasDerivAt_id' z))
  exact hh.unique (h.derivative hs hp hz t)

end Label

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
