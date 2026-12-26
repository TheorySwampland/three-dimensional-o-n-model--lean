module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Support.Patch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Scale

/-! A box centered at a rounded positive point of one test contains
the supports of both tests. Its radius pays for two displacements of
at most the physical support radius, and for one lattice rounding. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open Critical Scaling.Collision QFTInfra.Foundation

variable {D : ℝ} {i m j b : ℕ} {u : Spacing} {p : Point 2} {f : Fin 2 → RealTest}

private theorem radius_le (hD : 1 ≤ D) (hb : 64*D^2 ≤ (2:ℝ)^b)
    (hj : i+m = j) (hw : Width D m u) :
    u.val*D + (u.val*D + (step j).val) ≤ (step j).val * (2:ℝ)^(i+b) := by
  have ha : 0 < (step j).val := (step j).property
  have hs := (div_le_div_iff₀ (by positivity) u.property).mp (scale hD hw hj).1
  have h₁ : 1 ≤ (2:ℝ)^i * D^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hD)
  rw [pow_add]
  linarith only [ha, mul_le_mul_of_nonneg_right hs (zero_le_one.trans hD),
    mul_le_mul_of_nonneg_left h₁ ha.le,
    mul_le_mul_of_nonneg_left hb (mul_nonneg ha.le (by positivity : 0 ≤ (2:ℝ)^i))]

theorem support (hD : 1 ≤ D) (hb : 64*D^2 ≤ (2:ℝ)^b) (hj : i+m = j)
    (hw : Width D m u) (hf : Shape D f) (hp : ‖p‖ ≤ D) (X : Point 2)
    (l : Fin 2) (x : Site) (hx : x ∉ patch i b (cell (step j) (X + u.val • p))) :
    weights j (localize f X u) l x = 0 := by
  by_contra hn
  rw [weights, weight, localize_apply] at hn
  have h := hf.support l _ (right_ne_zero_of_mul (right_ne_zero_of_mul hn))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr u.property.le),
    inv_mul_le_iff₀ u.property, ← dist_eq_norm] at h
  have hd : dist X (X + u.val • p) ≤ u.val * D := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg u.property.le]
    exact mul_le_mul_of_nonneg_left hp u.property.le
  apply hx
  rw [mem_patch, ← mul_le_mul_iff_right₀ (step j).property, ← site_dist, ← dist_eq_norm]
  refine (dist_triangle _ X _).trans ((add_le_add h ?_).trans (radius_le hD hb hj hw))
  refine (dist_triangle _ (X + u.val • p) _).trans (add_le_add hd ?_)
  rw [dist_comm]
  exact rounded_dist _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
