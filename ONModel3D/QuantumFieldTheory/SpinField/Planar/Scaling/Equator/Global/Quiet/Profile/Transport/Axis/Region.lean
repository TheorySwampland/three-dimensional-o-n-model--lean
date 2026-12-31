module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Axis.Stream
import Mathlib.Tactic.Linarith

/-! The fixed annulus contains all variable roots and omits
every sensor within the small cell centered at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Rigid.Special.WallFilter
open Selection.Network.Eliminate.Origin.Cap
open scoped Topology ContDiff

variable {i : Fin 3} {n : ℕ} {x : Point 2}

def band (n : ℕ) := (box (3*n)).filter fun a => (n:ℝ)/2 ≤ ‖a‖

theorem band_outer (n : ℕ) : band n ⊆ box (3*n) := Finset.filter_subset _ _

theorem band_inner (n : ℕ) (a : Site) (ha : a ∈ band n) : (n:ℝ)/2 ≤ ‖a‖ :=
  (Finset.mem_filter.mp ha).2

theorem band_norm (hn : 0 < n) (a : Site) :
    ‖Stress.position (mesh n) a‖ = ‖a‖ / n := by
  have he : ‖Stress.position (mesh n) a‖ = (mesh n).val * ‖a‖ := norm_sample_site _ _
  rw [he,mesh_val hn,div_eq_inv_mul]

theorem band_gap (hn : 0 < n) {a : Site} (ha : a ∉ band n) :
    ‖Stress.position (mesh n) a‖ < 1/2 ∨ 3 < ‖Stress.position (mesh n) a‖ := by
  rw [band_norm hn,div_lt_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  by_cases h : a ∈ box (3*n)
  · have he : ¬ (n:ℝ)/2 ≤ ‖a‖ := fun e => ha (Finset.mem_filter.mpr ⟨h,e⟩)
    left
    linarith
  right
  have he := lt_of_not_ge (mt mem_box_norm.mpr h)
  simpa using he

theorem Stream.region (s : Stream i) (hn : 0 < n) {w : ℝ}
    (hw : w ≤ 1/1024) (hx : ‖x‖ ≤ 1/16384) :
    Region s.P (fun _ : Fin 1 => x) (fun _ => Pi.single i 1) n w (band n) := by
  constructor
  · intro _ p hp
    exact s.near (by linarith [norm_le_norm_sub_add p x])
  · intro a ha _
    have hd : 1/2 ≤ ‖Stress.position (mesh n) a‖ := by
      rw [band_norm hn,le_div_iff₀ (by positivity)]
      linarith only [band_inner n a ha]
    have he := norm_le_norm_sub_add (Stress.position (mesh n) a) x
    rw [norm_sub_rev] at he
    linarith only [hd,hx,hw,he]
  intro a ha
  rcases band_gap hn ha with h | h
  · refine ⟨Pi.single i 1,fun p hp => s.near ?_⟩
    linarith only [h,hp,hw,norm_le_norm_sub_add p (Stress.position (mesh n) a)]
  refine ⟨0,fun p hp => s.outside ?_⟩
  rw [norm_sub_rev] at hp
  linarith only [h,hp,hw,norm_le_norm_sub_add (Stress.position (mesh n) a) p]

theorem Stream.strain_zero (s : Stream i) (hn : 0 < n) {a : Site} (ha : a ∉ band n) :
    Linear.strain n s.P a = 0 := by
  ext u v
  rcases band_gap hn ha with h | h
  · exact Traction.strain_flat (s.near (by linarith)) u v
  exact Traction.strain_flat (s.outside (by linarith)) u v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
