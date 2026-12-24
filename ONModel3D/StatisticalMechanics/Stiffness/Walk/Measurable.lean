module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Tilt
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Disintegrate
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Measurability of the ratio of the partition functions of one colour in the
environment and in a parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory ProbabilityTheory
open Color
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Directional (adjacent)

variable {N : ℕ+} {β : ℝ}

/-- The ratio of the partition functions depends measurably on the environment. -/
theorem measurable_tilt {X : Type*} [MeasurableSpace X] (hβ : 0 ≤ β) (u : Spin N) (x : Site)
    {f : X → SpinConfiguration N} (hf : Measurable f) {r : X → ℝ} (hr : Measurable r) :
    Measurable fun z => tilt β (amplitude u.val (f z)) x (r z) := by
  let κ := (signKernel hβ 0 u).comap f hf
  have hs (y : Site) : Measurable fun p : X × (Site → Bool) => sign (p.2 y) :=
    (Frozen.continuous_sign y).measurable.comp measurable_snd
  have ha (y : Site) : Measurable fun p : X × (Site → Bool) => amplitude u.val (f p.1) y :=
    (measurable_amplitude u y).comp (hf.comp measurable_fst)
  have hF : Measurable fun p : X × (Site → Bool) =>
      Real.exp ((r p.1 - amplitude u.val (f p.1) x) *
        torque β 0 (amplitude u.val (f p.1)) x p.2) := by
    refine Real.measurable_exp.comp (((hr.comp measurable_fst).sub (ha x)).mul ?_)
    exact (hs x).mul (measurable_const.add ((Finset.measurable_fun_sum _ fun z _ =>
      (ha z).mul (hs z)).const_mul β))
  exact (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
