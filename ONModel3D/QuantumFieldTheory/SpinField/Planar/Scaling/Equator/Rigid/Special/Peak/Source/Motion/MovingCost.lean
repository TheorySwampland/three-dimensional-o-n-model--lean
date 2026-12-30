module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Dominated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Center the moving majorant over all other variables, including
the motion parameter. Its total mass is constant and it converges
pointwise off a measurable null graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open Cap (oppositeCost)
open Equator.Quiet.Sphere renaming weight → density

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {p y : X → Point 2} {g : X → ℝ} {n : ℝ} {l : Filter ι}

omit [SFinite μ] in
theorem chord_range_ae (hp : Measurable p) :
    ∀ᵐ v ∂μ.prod volume, chord (p v.1) v.2 ∈ Ioo (0 : ℝ) 4 := by
  have hpair : Measurable (fun v : X × Point 2 => (p v.1, v.2)) :=
    (hp.comp measurable_fst).prodMk measurable_snd
  have hm := Cap.measurable_chord.comp hpair
  exact (Measure.ae_prod_iff_ae_ae (hm measurableSet_Ioo)).mpr
    (.of_forall fun x => Cap.ae_chart (Cap.chord_range (p x)))

namespace WindowBound

variable (H : WindowBound n)

def majorCost (g : X → ℝ) (p y : X → Point 2) (v : X × Point 2) :=
  g v.1 * density 3 v.2 * H.major (p v.1) v.2 (y v.1)

theorem majorCost_split {Y : Type*} (g : Y → ℝ) (p y : Y → Point 2) :
    H.majorCost g p y = fun v =>
      (H.first + H.second) * fiberCost g p (fun s => 1 + oppositeCost s) v +
        H.localCost * fiberCost g y halfCost v := by
  funext v
  rw [majorCost, major, fiberCost, fiberCost, Cap.chord_comm v.2 (y v.1)]
  ring

omit [SFinite μ] in
theorem majorCost_integrable (hg : Integrable g μ) (hp : Measurable p) (hy : Measurable y) :
    Integrable (H.majorCost g p y) (μ.prod volume) := by
  rw [H.majorCost_split]
  exact ((fiber_integrable hg hp (measurable_const.add Cap.opposite_measurable)
    first_integrable).const_mul _).add
      ((fiber_integrable hg hy halfCost_measurable halfCost_integrable).const_mul _)

theorem majorCost_mass (hg : Integrable g μ) (hp : Measurable p) (hy : Measurable y)
    {r : X → Point 2} (hr : Measurable r) :
    (∫ v, H.majorCost g r y v ∂μ.prod volume) = ∫ v, H.majorCost g p y v ∂μ.prod volume := by
  have hk : Measurable (fun s => 1 + oppositeCost s) :=
    measurable_const.add Cap.opposite_measurable
  have hi := (fiber_integrable hg hy halfCost_measurable halfCost_integrable).const_mul H.localCost
  rw [H.majorCost_split, H.majorCost_split, integral_add
    ((fiber_integrable hg hr hk first_integrable).const_mul _) hi, integral_add
    ((fiber_integrable hg hp hk first_integrable).const_mul _) hi]
  simp only [integral_const_mul, fiber_mass hg hr hk first_integrable,
    fiber_mass hg hp hk first_integrable]

omit [SFinite μ] in
theorem majorCost_limit (g : X → ℝ) (hp : Measurable p) (y : X → Point 2)
    {r : ι → X → Point 2} (hr : ∀ x, Tendsto (fun i => r i x) l (𝓝 (p x))) :
    ∀ᵐ v ∂μ.prod volume, Tendsto (fun i => H.majorCost g (r i) y v)
      l (𝓝 (H.majorCost g p y v)) := by
  filter_upwards [chord_range_ae hp] with v hv
  have hc : ContinuousAt (fun q => oppositeCost (chord q v.2)) (p v.1) := by
    simp only [oppositeCost, Cap.chord_comm _ v.2]
    exact (continuousAt_const.sub ((Cap.smooth_chord v.2).continuous.continuousAt.div_const _)).inv₀
      (by change 1 - chord v.2 (p v.1) / 4 ≠ 0
          rw [Cap.chord_comm v.2]
          linarith only [hv.2])
  exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul
    (tendsto_const_nhds.add (hc.tendsto.comp (hr v.1)))).add tendsto_const_nhds)

end WindowBound


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
