module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Adaptive

/-! The first activation of a letter contributes its local inverse cube only. Its clipping diameter is independent of the observation mesh, and the old term can be integrated once over all disjoint first locations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space area)
open Spherical.Pressure.Convolution (inventory entry)
open MeasureTheory Metric
open scoped Classical ENNReal Topology

variable {g v : Graph} {d r : ℝ} {y z : Space}
set_option maxHeartbeats 900000

open Seed.Cap.Occupied.History (Cloud)
variable {a b : Cloud} {s : ℝ}

def adaptiveDensity (a : Cloud) (d : ℝ) (g : Graph) :=
  inverseCube ((Cloud.actual g).add a) d

theorem adaptive_density (a : Cloud) (hd : 0 < d) (g : Graph) (E : Set Space) :
    (∫ y in E, adaptiveDensity a d g y ∂area) ≤
      (d^3)⁻¹ * area.real E + 3*((Cloud.actual g).add a).cost d :=
  inverseCube_bound hd _ E

theorem adaptive_first (a : Cloud) (hd : 0 < d) (hs : 0 < s) (g v : Graph) (y : Space) :
    adaptiveDensity a d (Registration.Patch.union g v) y ≤
      adaptiveDensity a d g y + inverseCube (Cloud.actual v) s y := by
  change ((adaptive a d (Registration.Patch.union g v) y)^3)⁻¹ ≤ _
  rw [adaptive_append]
  rcases le_total (adaptive a d g y) (clipped (Cloud.actual v) d y) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (inverseCube_nonneg hs _ _)
  rw [min_eq_right h]
  rcases (clipped_le (Cloud.actual v) d y).eq_or_lt with he | he
  · have hh := (adaptive_le a d g y).trans_eq he.symm
    rw [h.antisymm hh]
    exact le_add_of_nonneg_right (inverseCube_nonneg hs _ _)
  obtain ⟨i,hi⟩ := clipped_source he
  have hh := (clipped_item (Cloud.actual v) s y i).trans_eq hi.symm
  have hv := clipped_pos hs (Cloud.actual v) y
  have hp := one_div_le_one_div_of_le (pow_pos hv 3) (pow_le_pow_left₀ hv.le hh 3)
  rw [one_div,one_div] at hp
  exact hp.trans (le_add_of_nonneg_left (inverseCube_nonneg hd _ _))

theorem first_integral (a : Cloud) (hd : 0 < d) (hs : 0 < s)
    (g v : Graph) (E : Set Space) :
    (∫ y in E, adaptiveDensity a d (Registration.Patch.union g v) y ∂area) ≤
      (∫ y in E, adaptiveDensity a d g y ∂area) +
      (s^3)⁻¹ * area.real E + 3*v.gap s := by
  have h₁ := inverseCube_integrable hd ((Cloud.actual g).add a) E
  have h₂ := inverseCube_integrable hs (Cloud.actual v) E
  rw [add_assoc]
  refine le_trans ?_ (add_le_add le_rfl (inverseCube_bound hs (Cloud.actual v) E))
  unfold adaptiveDensity
  rw [← integral_add h₁ h₂]
  exact integral_mono (inverseCube_integrable hd _ E) (h₁.add h₂)
    (adaptive_first a hd hs g v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
