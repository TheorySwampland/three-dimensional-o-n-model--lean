module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Diameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A retained word seen from its deleted cap. The largest and
smallest actual distances to that cap, rather than the number of
unvisited layers, bound its chart distortion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded

open QFTInfra.Foundation (Point)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology
open Spherical.Atlas Spherical.Atlas.Gap
open Network.Volume (dist_center unitVolume unitVolume_pos)
open Network.Flow
open Spherical.Mixed (Graph)

variable {z : Spherical.Atlas.Space} {B d R : ℝ} {g : Graph}

theorem chart_radius (hs : g.Safe B z) (hB : 1 ≤ B) (hz : ‖z‖ = 1)
    (hd : 0 < d) (h : ∀ i, d ≤ dist (g.point i) (-z)) (i : Fin g.word.1) :
    QFTInfra.Foundation.radius ((g.place z).2 i).center ≤ 4/d := by
  refine (le_div_iff₀ hd).mpr ?_
  have hu := radius_pole hz ((g.place z).2 i).center
  rw [hs.chart hB hz i] at hu
  exact (mul_le_mul_of_nonneg_left (h i) (Real.sqrt_nonneg _)).trans hu

theorem chart_size (hs : g.Safe B z) (hB : 1 ≤ B) (hz : ‖z‖ = 1)
    (hd : 0 < d) (h : ∀ i, d ≤ dist (g.point i) (-z)) (i : Fin g.word.1) :
    ((g.place z).2 i).last B ≤ 4/d := by
  have ha := hs i
  have hb := h i
  rw [hs.pole_distance hB hz] at ha hb
  rw [← g.slope_scale z B i,pow_two,mul_assoc,mul_comm (2:ℝ)] at ha
  have ht := le_of_mul_le_mul_left ha (g.slope_pos z i)
  refine (le_div_iff₀ hd).mpr ?_
  have hl := (Item.first_pos ((g.place z).2 i)).trans_le (Item.first_le hB _)
  linarith only [ht,mul_le_mul_of_nonneg_left hb hl.le]

theorem wide {u : ℝ} (hu : 0 ≤ u) (hR : 1/2 ≤ R) :
    Spherical.Atlas.Gap.cost u R ≤ supplement (u*R) := by
  have hp : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hf := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hR 3
  have h₁ : (R^3)⁻¹ ≤ 8 := (inv_le_comm₀ (by positivity) (by norm_num)).mpr
    (by linarith only [hf])
  have h₂ : (4*u+2)/2 ≤ 4*(u*R)+2 := by
    linarith only [mul_le_mul_of_nonneg_left hR hu]
  have h₃ := Real.log_le_log (by positivity) h₂
  have ha : 0 ≤ area.real Set.univ := measureReal_nonneg
  unfold Spherical.Atlas.Gap.cost supplement outerCost
  linarith only [ha,unitVolume_pos,mul_le_mul_of_nonneg_right h₁ ha,
    mul_le_mul_of_nonneg_left h₃ unitVolume_pos.le]

theorem chart_gap (hs : g.Safe B z) (hB : 1 ≤ B) (hz : ‖z‖ = 1)
    (hR : 0 < R) (hw : ∀ i, dist (g.point i) (-z) ≤ R) {u : ℝ} (hu : 0 ≤ u) :
    gaps (g.place z).2 u ≤ 8^3*g.gap R + supplement (u*R) := by
  let x := fun i : Fin g.word.1 => ((g.place z).2 i).center
  let t := fun i : Fin g.word.1 => ((g.place z).2 i).first
  have ht (i) : g.initialScale i ≤ Spherical.Atlas.unit (x i) * t i :=
    (g.place_initial z i).ge
  have he : chart z ∘ x = g.point := funext (hs.chart hB hz)
  unfold Graph.gap
  rw [← he]
  rcases le_total R (1/2) with hr|hr
  · exact narrow hz g.initial_pos ht hR hr
      (fun i => (congrArg (dist · (-z)) (hs.chart hB hz i)).trans_le (hw i)) hu
  exact (Spherical.Atlas.Gap.large hz g.initial_pos ht hR hu).trans (add_le_add le_rfl (wide hu hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end
