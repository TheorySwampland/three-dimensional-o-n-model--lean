module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Span.Capture
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Chord

/-! A finite signal uses only the boxes whose sampling centers lie in
the smooth support. For large grids the fixed local box radius fits
within the prescribed interior or exterior margin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Filter Stress Letter.Packet.Field
open StatisticalMechanics (move mem_move)
open Speed.Depth.Radial.Magnetic.Spin
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Grid (norm_embed)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {ι : Type} {l : ι → Fin 2} {f : ι → RealTest}

namespace Signal

variable (s : Signal v l f)

private theorem center_radius (N : ℕ) (j : Site) :
    radius (Unity.center s.stride N j) = radius (embed (s.stride • j)) / (screen N).val := by
  have hc : Unity.center s.stride N j = (Unity.mesh N).val • embed (s.stride • j) := by
    rw [Unity.center, map_nsmul, Nat.cast_smul_eq_nsmul]
  rw [hc, Geometry.radius_smul (Unity.mesh N).property.le, div_eq_inv_mul]
  change (1 / (2 * (N : ℝ) + 1)) * _ = (2 * (N : ℝ) + 1)⁻¹ * _
  rw [one_div]

private theorem sites_near {N : ℕ} {x : Site} (hx : x ∈ s.sites N) :
    ∃ (j : Site) (i : ι), Unity.center s.stride N j ∈ tsupport ⇑(f i) ∧
      ‖x - s.stride • j‖ ≤ (s.size : ℝ) := by
  obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
  refine ⟨j, i, s.support i N j hi, mem_box_norm.mp ((mem_move (s.stride • j) _).mp ?_)⟩
  rwa [show s.stride • j + (x - s.stride • j) = x by abel]

theorem sites_inside (hf : ∀ i y, y ∈ tsupport ⇑(f i) → radius y < 1/3) :
    ∀ᶠ N in atTop, s.sites N ⊆ box N := by
  filter_upwards [eventually_ge_atTop (3 * s.size + 1)] with N hN x hx
  have hN' : 3 * (s.size : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨j, i, hj, hdist⟩ := s.sites_near hx
  have hcenter := hf i _ hj
  rw [s.center_radius] at hcenter
  have hrad := (div_lt_iff₀ (screen N).property).mp hcenter
  have hnorm : ‖s.stride • j‖ ≤ radius (embed (s.stride • j)) :=
    (norm_embed _).symm.le.trans (Collision.norm_le_radius _)
  have hx' := norm_le_norm_sub_add x (s.stride • j)
  apply mem_box_norm.mpr
  change radius (embed (s.stride • j)) < 1/3 * (2 * (N : ℝ) + 1) at hrad
  linarith only [hN', hrad, hnorm, hdist, hx']

theorem sites_outside (hf : ∀ i y, y ∈ tsupport ⇑(f i) → 2 < radius y) :
    ∀ᶠ N in atTop, Low.distant (screen N) (s.sites N) := by
  filter_upwards [eventually_ge_atTop (s.size + 1)] with N hN
  have hN' : (s.size : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hbound (x : Site) (hx : x ∈ s.sites N) :
      (screen N).val + 2 ≤ radius (embed x) := by
    obtain ⟨j, i, hj, hdist⟩ := s.sites_near hx
    have hcenter := hf i _ hj
    rw [s.center_radius] at hcenter
    have hrad := (lt_div_iff₀ (screen N).property).mp hcenter
    have htri := Stress.Fixed.Shell.Plane.radius_sub (embed (s.stride • j)) (embed x)
    have hnear : radius (embed (s.stride • j) - embed x) ≤ 2 * (s.size : ℝ) := by
      rw [← Geometry.radius_neg, neg_sub, ← map_sub, ← Geometry.interaction_radius]
      exact (Collision.Ring.radius_le_two_norm _).trans
        (mul_le_mul_of_nonneg_left ((norm_embed _).le.trans hdist) (by norm_num))
    change 2 * (2 * (N : ℝ) + 1) < radius (embed (s.stride • j)) at hrad
    change 2 * (N : ℝ) + 1 + 2 ≤ radius (embed x)
    linarith only [hN', hrad, htri, hnear]
  refine ⟨fun hz => ?_, hbound⟩
  have hzero := hbound 0 hz
  simp [radius] at hzero
  exact (not_le_of_gt (add_pos (screen N).property two_pos)) hzero

end Signal
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
