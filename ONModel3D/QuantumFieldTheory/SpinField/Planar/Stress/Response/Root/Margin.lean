module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Ordinary

/-! A common geometric margin separates the active cells from either
external probe, even after retaining the full hundred-width crop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Mesh.Root (Nets)
open Scaling Metric


variable {N : Nets} {b : Bool} {w : Nets.Sample} {a i : Site}
    {n : ℕ} {h M A : ℝ} {u : Test} {R : Local.Region u}

structure Ready (R : Local.Region u) (n : ℕ) (A h : ℝ) : Prop extends Scale n A h where
  flat : (mesh n).val + 100 * (h * Mesh.depth A h) ≤ R.radius
  away : (mesh n).val + 100 * (h * Mesh.depth A h) ≤ R.margin.radius

theorem Scale.mesh_le (s : Scale n A h) : (mesh n).val ≤ h := by
  have hn := s.positive
  rw [mesh_val hn, inv_le_iff_one_le_mul₀ (by positivity)]
  linarith [s.length]

theorem Scale.width_le (s : Scale n A h) : (mesh n).val ≤ h * Mesh.depth A h :=
  s.mesh_le.trans (le_mul_of_one_le_right s.spacing.le s.depth)

theorem ready_small (R : Local.Region u) (A : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n, Scale n A h → Ready R n A h := by
  have ht := (Coarse.width_tends A).const_mul 101
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const R.pos, ht.eventually_le_const R.margin.pos]
    with h h₁ h₂ n s
  unfold Local.width at h₁ h₂
  exact ⟨s, by linarith [s.width_le], by linarith [s.width_le]⟩

theorem anchor_error (hi : i ∈ N.single w a b) (n : ℕ) :
    ‖(mesh n).val • N.point w (b,i) - position (mesh n) a‖ ≤ (mesh n).val := by
  have he : N.anchor w (b,i) = a := (N.wide_frame w.1 b).mem_labels.mp hi
  have hp := N.point_anchor w (b,i)
  rw [he] at hp
  change ‖(mesh n).val • _ - (mesh n).val • Mesh.Root.embed a‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mesh n).property.le]
  exact mul_le_of_le_one_right (mesh n).property.le hp

theorem Ready.far (s : Ready R n A h)
    (ha : a ∈ R.roots (mesh n)) (hi : i ∈ N.single w a b)
    {x y : Point 2} (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right) (j : Fin 2) :
    100 * (h * Mesh.depth A h) <
      radius (![x,y] j - (mesh n).val • N.point w (b,i)) := by
  by_contra! hd
  have ht := (Collision.norm_le_radius _).trans hd
  have hm : dist (position (mesh n) a) (![x,y] j) ≤ R.margin.radius := by
    rw [dist_comm, dist_eq_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((mesh n).val • N.point w (b,i)) _).trans ?_
    linarith [anchor_error hi n, s.away]
  have hk := (R.mem_roots _ _).mp ha
  fin_cases j
  · exact Set.disjoint_left.mp R.apart.left hk (mem_cthickening_of_dist_le _ _ _ _ hx hm)
  · exact Set.disjoint_left.mp R.apart.right hk (mem_cthickening_of_dist_le _ _ _ _ hy hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
