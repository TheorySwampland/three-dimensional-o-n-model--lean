module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Half
import Mathlib.Tactic.Linarith

/-! Away from the two endpoint rays the truncated spherical windows
all approach the same window in the plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set Real
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open scoped Topology

theorem Upper.window {d A : ℝ} {F : Point 2 → ℝ} (h : Upper d A F) (n : ℕ) :
    Stack.Window n ((n:ℝ)+1) (h.cut n) where
  window := ⟨Upper.cut_compact _ _,fun x => mul_nonneg (h.nonneg x) (curb_nonneg _ _)⟩
  extent x hx := le_of_not_gt fun h' => hx (by
    rw [Upper.cut_apply, curb_far (by linarith only [h',sq_nonneg (radius x - 1),
      (n.cast_nonneg : (0:ℝ) ≤ n)]), mul_zero])
  gap x hx := le_of_not_gt fun h' => hx (by rw [Upper.cut_apply,curb_zero h'.le,mul_zero])

namespace Hemisphere

theorem upper (d : ℝ) : Upper d 1 (Sphere.weight d) :=
  ⟨(Sphere.smooth_weight d).contDiffOn,fun x => (Sphere.weight_pos d x).le,fun _ => (one_mul _).ge⟩

theorem test_eq (d : ℝ) (n : ℕ) : Sphere.test d n = (upper d).cut n := by
  refine SchwartzMap.ext fun x => ?_
  change Sphere.cut d n x = Sphere.weight d x * curb n x
  rw [Sphere.cut,curb,mul_assoc]

theorem window (d : ℝ) (n : ℕ) : Stack.Window n ((n:ℝ)+1) (Sphere.test d n) := by
  rw [test_eq]
  exact (upper _).window _

theorem bound (d : ℝ) (n : ℕ) (x : Point 2) :
    Sphere.test d n x ≤ 1 * Sphere.weight d x := by
  rw [one_mul]
  exact Sphere.le_weight d n x

theorem leaf_eventually (d : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (p : Plane) :
    ∀ᶠ n in atTop, leaf n (Sphere.test d n) θ p =
      max (p 1) 0 * (1 + ‖p‖^2/4)^(-d) := by
  rcases le_or_gt (p 1) 0 with hp|hp
  · exact .of_forall fun n => by
      rw [leaf,smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg hp),
        mul_zero,zero_mul,max_eq_right hp,zero_mul]
  have he : leafPoint θ p ∈ future := by
    change 0 < leafPoint θ p 0
    rw [leafPoint_zero]
    exact mul_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) hp
  filter_upwards [Sphere.exhaust d (leafPoint θ p),
    (tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually_ge_atTop 1] with n hn hm
  rw [leaf,hn,indicator_of_mem he,Sphere.weight,leafPoint_radius,
    smoothTransition.one_of_one_le hm,mul_one,max_eq_left hp.le]

end Hemisphere
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
