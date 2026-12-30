module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Oscillation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! The inverse-distance bounds can be centered at any measurable
function of all earlier integration parameters. Their total mass
is independent of that function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open Cap (area integral_area integrable_area integrable_centered measurable_chord)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {p : X → Point 2} {g : X → ℝ} {f : ℝ → ℝ}

def fiberCost (g : X → ℝ) (p : X → Point 2) (f : ℝ → ℝ) (v : X × Point 2) :=
  g v.1 * (density 3 v.2 * f (chord (p v.1) v.2))

omit [SFinite μ] in
theorem fiber_integrable (hg : Integrable g μ) (hp : Measurable p) (hf : Measurable f)
    (hi : Integrable (fun z => f (chord 0 z)) area) :
    Integrable (fiberCost g p f) (μ.prod volume) := by
  have hpair : Measurable (fun v : X × Point 2 => (p v.1, v.2)) :=
    (hp.comp measurable_fst).prodMk measurable_snd
  have hc := hf.comp (measurable_chord.comp hpair)
  have hm := ((smooth_weight 3).continuous.measurable.comp measurable_snd).mul hc
  refine (integrable_prod_iff (f := fiberCost g p f)
    (hg.aestronglyMeasurable.comp_fst.mul hm.aestronglyMeasurable)).mpr ?_
  refine ⟨.of_forall fun x =>
    (integrable_area.mp (integrable_centered (f := f) hi (p x))).const_mul (g x), ?_⟩
  refine (hg.norm.mul_const (∫ z, ‖f (chord 0 z)‖ ∂area)).congr (.of_forall fun x => ?_)
  rw [← Cap.centered (p x) (fun r => ‖f r‖), integral_area]
  simp only [fiberCost, norm_mul, Real.norm_of_nonneg (density_pos _ _).le, integral_const_mul]

theorem fiber_mass (hg : Integrable g μ) (hp : Measurable p) (hf : Measurable f)
    (hi : Integrable (fun z => f (chord 0 z)) area) :
    (∫ v, fiberCost g p f v ∂μ.prod volume) = (∫ x, g x ∂μ) * ∫ z, f (chord 0 z) ∂area := by
  rw [integral_prod _ (fiber_integrable hg hp hf hi), ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [fiberCost]
  rw [integral_const_mul, ← Cap.centered (p x) f, integral_area]

theorem halfCost_integrable :
    Integrable (fun z => halfCost (chord 0 z)) area :=
  Cap.power_integrable (by norm_num : (9 / 8 : ℝ) ∈ Ioo 0 (3 / 2))

theorem halfCost_measurable : Measurable halfCost :=
  measurable_id.pow_const _

theorem first_integrable :
    Integrable (fun z => 1 + Cap.oppositeCost (chord 0 z)) area :=
  (integrable_const 1).add Cap.opposite_integrable

theorem density_integrable : Integrable (density 3) :=
  weight_integrable (by norm_num)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
