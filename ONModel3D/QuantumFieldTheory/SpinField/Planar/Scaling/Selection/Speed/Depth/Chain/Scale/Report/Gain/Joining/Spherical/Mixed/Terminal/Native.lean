module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Account
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The area bound of a native chart only consumes the part in
its reserved region. A single comparison of units covers every
level of the interior graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open MeasureTheory Metric Set
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass mass_finite balls center dist_center omega)
variable {v w : Family} {D C H B s : ℝ}

open Network.Volume (measurable_center)
open Atlas.Gap (cover cover_measurable)
variable {g : Graph} {z : Atlas.Space} {U : Set Atlas.Space} {K : ℝ}

def Visits (g : Graph) (z : Atlas.Space) (C : ℝ) (w : Family) :=
  ∀ j, ∃ i, g.initialScale i ≤ C * (w.2 j).first ∧
    dist (Atlas.chart z (w.2 j).center) (g.point i) + (w.2 j).first ≤ C * (w.2 j).first

def Confined (z : Atlas.Space) (w : Family) (D : ℝ) (U : Set Atlas.Space) :=
  ∀ j, ball (Atlas.chart z (w.2 j).center) D ⊆ U

theorem Visits.mass (h : Visits g z C w) (hc : 1 ≤ C)
    (hz : ‖z‖ = 1) (hk : ∀ i, radius (w.2 i).center ≤ K)
    (hm : MeasurableSet U) (hf : Confined z w D U)
    {r : ℝ} (hr : r ≤ D) (hD : D ≤ K) :
    Network.Volume.mass (fun i => (w.2 i).center) (fun i => (w.2 i).first) r ≤
      (1+K^2)^3 * Atlas.area.real (U ∩ cover g.point g.initialScale (C*r)) := by
  let S := balls (fun i => (w.2 i).center) (fun i => (w.2 i).first) r
  let V := Network.Volume.center ⁻¹' S
  have hs : MeasurableSet S := Network.Volume.measurableSet_balls ..
  have hv : volume V = volume S :=
    (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hs.nullMeasurableSet
  unfold Network.Volume.mass
  change volume.real S ≤ _
  rw [measureReal_def,← hv]
  refine Atlas.area_lower hz (hm.inter (cover_measurable ..)) (measurable_center hs) ?_ ?_
  · intro x hx
    obtain ⟨j,hj,ht⟩ := mem_iUnion.mp (show Network.Volume.center x ∈ S from hx)
    rw [mem_ball,dist_center] at ht
    have ht' := (Atlas.chart_short z x (w.2 j).center).trans_lt ht
    obtain ⟨i,h₁,h₂⟩ := h j
    refine ⟨hf j (mem_ball.mpr (ht'.trans_le hr)),mem_iUnion.mpr
      ⟨i,h₁.trans (mul_le_mul_of_nonneg_left hj (zero_le_one.trans hc)),mem_ball.mpr ?_⟩⟩
    linarith only [h₂,ht',mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hc),
      dist_triangle (Atlas.chart z x) (Atlas.chart z (w.2 j).center) (g.point i)]
  intro x hx
  obtain ⟨i,_,hd⟩ := mem_iUnion.mp (show Network.Volume.center x ∈ S from hx)
  rw [mem_ball,dist_center] at hd
  have hu := dist_triangle (Network.Volume.center x) (Network.Volume.center (w.2 i).center) (Network.Volume.center 0)
  simp only [dist_center,sub_zero] at hu
  linarith only [hu,hk i,hd,hr,hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Read a local family against its charged physical region. The
comparison of units uses the actual target points of the original
occurrences rather than a count of endpoints. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open MeasureTheory Metric Set
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass mass_finite balls center dist_center omega)
variable {v w : Family} {D C H B s : ℝ}

open Network.Volume (measurable_center)
open Atlas.Gap (cover cover_measurable)
variable {g : Graph} {z : Atlas.Space} {U : Set Atlas.Space} {K : ℝ}

theorem part_mono (g : Graph) (U : Set Atlas.Space) (hs : D ≤ s) :
    part g D U ≤ part g s U :=
  setIntegral_mono_set (integrable ..) (.of_forall (positive g U))
    (.of_forall (Ioc_subset_Ioc_right hs))

theorem Visits.gap (h : Visits g z C w) (hc : 1 ≤ C)
    (hz : ‖z‖ = 1) (hk : ∀ i, radius (w.2 i).center ≤ K)
    (hm : MeasurableSet U) (hf : Confined z w D U)
    (hd : breadth B w.2 ≤ D) (hD : D ≤ K) (hs : C*D ≤ s) :
    gaps w.2 (breadth B w.2) ≤ (1+K^2)^3 * C^3 * part g s U := by
  refine (omega_mono (z := fun i => (w.2 i).center) (fun i => (w.2 i).first_pos) hd).trans ?_
  refine (dilation (H := (1+K^2)^3) (C := C)
    (f := Network.Volume.mass (fun i => (w.2 i).center) (fun i => (w.2 i).first))
    (g := fun r => Atlas.area.real (U ∩ cover g.point g.initialScale r))
    (Network.Volume.integrable _ _ D (fun i => (w.2 i).first_pos))
    (integrable g U _) ((breadth_nonneg B w.2).trans hd) (zero_lt_one.trans_le hc)
    (fun _ hr => h.mass hc hz hk hm hf hr.2 hD)).trans ?_
  have := zero_lt_one.trans_le hc
  exact mul_le_mul_of_nonneg_left (part_mono g U hs) (by positivity)

theorem Based.visits (h : Based C v w)
    (ht : ∀ i, ∃ j, g.point j = Atlas.chart z (v.2 i).center ∧
      g.initialScale j ≤ (v.2 i).first) : Visits g z C w := by
  intro i
  obtain ⟨k,h₁,h₂⟩ := h i
  obtain ⟨j,hj,hj'⟩ := ht k
  refine ⟨j,hj'.trans h₁,?_⟩
  rw [hj]
  exact (add_le_add (Atlas.chart_short ..) le_rfl).trans h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
