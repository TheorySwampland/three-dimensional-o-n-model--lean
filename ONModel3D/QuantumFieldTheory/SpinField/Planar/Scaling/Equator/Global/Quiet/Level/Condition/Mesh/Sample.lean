module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Cut.Split

/-! Sample an upper density at the physical locations, using time
reflection on the lower half of the volume. The values assigned on
the plane are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh

open Critical StatisticalMechanics
open Equator.Prior.Volume (fold fold_zero fold_of_ne fold_box)
open QFTInfra.Foundation (Point)

def location (a : Spacing) (x : Site) : Point 2 :=
  fun k => a.val * ↑(if k = 0 then |x k| else x k)

theorem location_apply (a : Spacing) (x : Site) (k : Fin 3) :
    location a x k = a.val * ↑(if k = 0 then |x k| else x k) := rfl

theorem location_fold (a : Spacing) (x : Site) : location a (fold x) = location a x := by
  funext k
  by_cases hk : k = 0
  · subst k
    simp [location_apply]
  rw [location_apply,location_apply,ite_eq_right hk,ite_eq_right hk,fold_of_ne _ hk]

theorem location_upper (a : Spacing) {x : Site} (hx : 0 ≤ x 0) :
    location a x = fun k => a.val * (x k : ℝ) := by
  funext k
  by_cases hk : k = 0
  · subst k
    simp [location_apply,abs_of_nonneg hx]
  rw [location_apply,ite_eq_right hk]

theorem norm_location (a : Spacing) (x : Site) : ‖location a x‖ = a.val * ‖x‖ := by
  have ha : 0 < a.val := a.property
  have he (k : Fin 3) : ‖location a x k‖ = a.val * ‖x k‖ := by
    rw [location_apply,Real.norm_eq_abs,abs_mul,abs_of_pos ha,Int.norm_eq_abs]
    split <;> simp
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (mul_nonneg ha.le (norm_nonneg _))).mpr
    fun k => (he k).trans_le (mul_le_mul_of_nonneg_left (norm_le_pi_norm x k) ha.le)) ?_
  rw [← le_div_iff₀' ha,pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) ha.le)]
  intro k
  rw [le_div_iff₀' ha,← he k]
  exact norm_le_pi_norm _ _

def sample (z : Collision.UnitFn) (a : Spacing) (H : Point 2 → ℝ) (n : ℕ) (i : ↥(box n)) :=
  H (location a i.val) * dose z a

theorem sample_apply (z : Collision.UnitFn) (a : Spacing) (H : Point 2 → ℝ)
    (n : ℕ) (i : ↥(box n)) : sample z a H n i = H (location a i.val) * dose z a := rfl

theorem sample_nonneg (z : Collision.UnitFn) (a : Spacing) {H : Point 2 → ℝ}
    (h : ∀ x, 0 ≤ H x) (n : ℕ) : 0 ≤ sample z a H n :=
  fun _ => mul_nonneg (h _) (dose_pos z a).le

theorem sample_fold (z : Collision.UnitFn) (a : Spacing) (H : Point 2 → ℝ) (n : ℕ) (x : Site) :
    Cut.extend (sample z a H n) (fold x) = Cut.extend (sample z a H n) x := by
  by_cases hx : x ∈ box n
  · rw [Cut.extend,Cut.extend,dite_eq_left hx,dite_eq_left (fold_box.mpr hx)]
    simp only [sample_apply,location_fold]
  rw [Cut.extend,Cut.extend,dite_eq_right hx,dite_eq_right (mt fold_box.mp hx)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh
end
