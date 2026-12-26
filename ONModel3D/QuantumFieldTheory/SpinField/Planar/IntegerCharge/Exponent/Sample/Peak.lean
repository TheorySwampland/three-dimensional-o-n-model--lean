module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Geometry
import Mathlib.Tactic.FieldSimp

/-! A positive patch of either test supplies a full lattice box of
large weights. The center is chosen for that test alone, with one mesh
of slack for rounding. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open Critical Scaling.Collision QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {D : ℝ} {i m j : ℕ} {u : Spacing} {p : Point 2} {f : Fin 2 → RealTest}

@[expose] noncomputable def floor (D : ℝ) : ℝ := 1 / ((16*D)^3 * D)

theorem floor_pos (hD : 1 ≤ D) : 0 < floor D := by
  have hd := zero_lt_one.trans_le hD
  unfold floor
  positivity

theorem weights_localize (j : ℕ) (f : Fin 2 → RealTest) (X : Point 2) (u : Spacing)
    (l : Fin 2) (x : Site) :
    weights j (localize f X u) l x =
      ((step j).val / u.val)^3 * f l (u.val⁻¹ • (latticePoint (step j).val x - X)) := by
  rw [weights, weight, localize_apply, div_pow, div_eq_mul_inv, mul_assoc]

private theorem core_distance (a : Spacing) (Y : Point 2) (x : Site)
    (hx : x ∈ core i (cell a Y)) :
    ‖latticePoint a.val x - Y‖ ≤ a.val * (8 * (2:ℝ)^i) := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rw [← dist_eq_norm]
  refine (dist_triangle _ (rounded a Y) Y).trans ((add_le_add le_rfl (rounded_dist a Y)).trans ?_)
  rw [dist_eq_norm, rounded, site_dist, add_sub_cancel_right, ← mul_add_one]
  apply mul_le_mul_of_nonneg_left _ a.property.le
  linarith only [Box.inside hy, one_le_pow₀ (n := i) (one_le_two : (1:ℝ) ≤ 2)]

private theorem core_near (hD : 1 ≤ D) (hw : Width D m u) (hj : i + m = j)
    (X : Point 2) (x : Site) (hx : x ∈ core i (cell (step j) (X + u.val • p))) :
    ‖u.val⁻¹ • (latticePoint (step j).val x - X) - p‖ ≤ 1 / D := by
  have hd := zero_lt_one.trans_le hD
  have hu : 0 < u.val := u.property
  have he : u.val⁻¹ • (latticePoint (step j).val x - X) - p =
      u.val⁻¹ • (latticePoint (step j).val x - (X + u.val • p)) := by
    symm
    rw [← sub_sub, smul_sub, inv_smul_smul₀ hu.ne']
  rw [he, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hu).le]
  refine (mul_le_mul_of_nonneg_left (core_distance _ _ _ hx) (inv_pos.mpr hu).le).trans ?_
  rw [← mul_assoc, ← div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_right (scale hD hw hj).2 (by positivity)).trans_eq (by field_simp)

theorem peak (hD : 1 ≤ D) (hw : Width D m u) (hj : i + m = j) {l : Fin 2}
    (hp : ∀ x, ‖x-p‖ ≤ 1 / D → 1 / D ≤ f l x) (X : Point 2) (x : Site)
    (hx : x ∈ core i (cell (step j) (X + u.val • p))) :
    floor D / Box.vol i ≤ weights j (localize f X u) l x := by
  have hd := zero_lt_one.trans_le hD
  have hs := (scale hD hw hj).1
  have hpos := (by positivity : 0 < 1 / (16 * D * (2:ℝ)^i)).trans_le hs
  rw [weights_localize]
  refine (le_of_eq ?_).trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hs 3)
    (hp _ (core_near hD hw hj X x hx)) (by positivity) (by positivity))
  unfold floor Box.vol
  field_simp

theorem cap (hD : 1 ≤ D) (hw : Width D m u) (hj : i + m = j) (hf : Shape D f)
    (X : Point 2) (l : Fin 2) (x : Site) :
    weights j (localize f X u) l x ≤ D / Box.vol i := by
  have hd := zero_lt_one.trans_le hD
  have hs : (step j).val / u.val ≤ 1 / (2:ℝ)^i :=
    (scale hD hw hj).2.trans (one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith only [hD])))
  have hp := div_pos (step j).property u.property
  rw [weights_localize]
  refine (mul_le_mul (pow_le_pow_left₀ hp.le hs 3) (hf.upper l _)
    (hf.nonneg l _) (by positivity)).trans_eq ?_
  rw [Box.vol, div_pow, one_pow, one_div, inv_mul_eq_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
