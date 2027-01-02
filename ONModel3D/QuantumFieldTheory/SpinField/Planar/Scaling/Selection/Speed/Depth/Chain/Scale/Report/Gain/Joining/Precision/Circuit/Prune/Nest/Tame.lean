module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Region.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Sphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Record the conformal scale at each center. Its relative oscillation is linear in the distance divided by the parent radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Network.Diagram (radius_triangle radius_distance_comm)
open Stress.Geometry (radius_smul radius_pos)
open Critical (Spacing)
open scoped Classical

local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

variable {x y z u v : Point 2} {r R t : ℝ} {f : Point 2 → Point 2} {k : Point 2 → ℝ}

def patch (x : Point 2) (r : ℝ) := {y | ρ (y-x) ≤ 2*r}

theorem radius_nn (x : Point 2) : 0 ≤ ρ x := Real.sqrt_nonneg _

theorem self_mem (hr : 0 ≤ r) (x : Point 2) : x ∈ patch x r := by
  change ρ (x-x) ≤ _
  rw [← Network.Volume.dist_center,dist_self]
  exact mul_nonneg zero_le_two hr

theorem patch_distance (hy : y ∈ patch x r) (hz : z ∈ patch x r) : ρ (y-z) ≤ 4*r := by
  change ρ (y-x) ≤ 2*r at hy
  change ρ (z-x) ≤ 2*r at hz
  have ht := radius_triangle y x z
  rw [radius_distance_comm x z] at ht
  linarith only [hy,hz,ht]

structure Tame (x : Point 2) (r : ℝ) (f : Point 2 → Point 2) (k : Point 2 → ℝ) : Prop where
  radius : 0 < r
  positive : ∀ y ∈ patch x r, 0 < k y
  metric : ∀ y ∈ patch x r, ∀ z ∈ patch x r, ρ (f y-f z) = k y * k z * ρ (y-z)
  slope : ∀ y ∈ patch x r, ∀ z ∈ patch x r, k y ≤ k z + k z * (ρ (y-z)/(16*r))

theorem standard (x : Point 2) (hr : 0 < r) : Tame x r id (fun _ => 1) := by
  refine ⟨hr,fun _ _ => one_pos,fun _ _ _ _ => by simp,fun y _ z _ =>
    le_add_of_nonneg_right (mul_nonneg zero_le_one (div_nonneg (radius_nn _) (by positivity)))⟩

namespace Tame

variable (h : Tame x r f k)
include h

theorem center : 0 < k x := h.positive x (self_mem h.radius.le x)

theorem compare (hy : y ∈ patch x r) (hz : z ∈ patch x r) : k y ≤ 2*k z := by
  have hr := h.radius
  have hk := h.positive _ hz
  have ht : ρ (y-z) / (16*r) ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ) < 16*r)).mpr
      ((patch_distance hy hz).trans (by linarith only [hr]))
  exact (h.slope _ hy _ hz).trans (by
    linarith only [mul_le_of_le_one_right hk.le ht])

theorem smaller (hsub : patch y R ⊆ patch x r) (hR : 0 < R) (hle : R ≤ r) :
    Tame y R f k := by
  refine ⟨hR,fun _ hz => h.positive _ (hsub hz),
    fun _ hu _ hv => h.metric _ (hsub hu) _ (hsub hv),?_⟩
  intro u hu v hv
  refine (h.slope _ (hsub hu) _ (hsub hv)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (h.positive _ (hsub hv)).le))
  exact div_le_div_of_nonneg_left (radius_nn _) (by positivity)
    (mul_le_mul_of_nonneg_left hle (by norm_num))

end Tame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
