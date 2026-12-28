module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal.Row

/-! For two prescribed points in the same unit cell, choose a
single sine with phase at their midpoint. An open ball around
these coefficients still moves them apart in the chosen projection.
All radii are independent of the separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open NonGaussian.Height.Wave (Space Table Coeff field term abs_coord_le norm_le_of_coord
  norm_field_sub_le)
open NonGaussian.Height.Normal (Pair Form cube coeff coeff_value rotate_fst row row_apply
  row_bound axis axis_norm large_row)
open Metric

variable {A : Form} {x y : Space} {q p : Pair}

def sinusoid (i j : Fin 3) (m a : ℝ) : Pair :=
  (row i ((a * Real.cos m) • axis j),row i ((-a * Real.sin m) • axis j))

theorem sinusoid_norm (i j : Fin 3) (m a : ℝ) : ‖sinusoid i j m a‖ ≤ |a| := by
  rw [sinusoid,Prod.norm_def]
  refine max_le ((row_bound _ _).trans ?_) ((row_bound _ _).trans ?_)
  · rw [norm_smul,axis_norm,mul_one,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [norm_smul,axis_norm,mul_one,Real.norm_eq_abs,abs_mul,abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

theorem in_cube (h : ‖q‖ ≤ 1) : q ∈ cube := by
  rw [Prod.norm_def] at h
  constructor <;> rw [mem_closedBall,dist_zero_right]
  · exact (max_le_iff.mp h).1
  exact (max_le_iff.mp h).2

theorem sinusoid_field (i j : Fin 3) (m a : ℝ) (ha : |a| ≤ 1) (x : Space) :
    field (coeff (sinusoid i j m a)) x = (a * Real.sin (x j - m)) • axis i := by
  have h := in_cube ((sinusoid_norm i j m a).trans ha)
  ext k
  change (∑ l, term (coeff (sinusoid i j m a) k l) (x l)) = _
  simp only [coeff_value h,rotate_fst]
  by_cases he : k = i
  · subst k
    rw [Finset.sum_eq_single j]
    · simp [sinusoid,row_apply,axis,Real.sin_sub]
      ring
    · intro t _ ht
      simp [sinusoid,row_apply,axis,ht]
    simp
  simp [sinusoid,row_apply,axis,he]

theorem direction_exists (hx : 0 < ‖x‖) : ∃ j : Fin 3, ‖x‖ / 3 ≤ |x j| := by
  by_contra! h
  have he := norm_le_of_coord (x := x) (by positivity : 0 ≤ ‖x‖ / 3)
    (fun i => (h i).le)
  linarith only [he,hx]

theorem sine_lower {t : ℝ} (ht : |t| ≤ 3/2) : |t| / 2 ≤ |Real.sin t| := by
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht 2) (abs_nonneg t)
  have he := (abs_sub_abs_le_abs_sub t (Real.sin t)).trans (Real.abs_sub_sin_le t)
  linarith only [he,h,abs_nonneg t]


theorem tuned (hA : ‖A‖ = 1) (h₀ : 0 < ‖x-y‖) (h₁ : ‖x-y‖ ≤ 3) :
    ∃ p : Pair, ‖p‖ ≤ 1/2 ∧ ‖x-y‖ / 36 ≤ A (field (coeff p) x - field (coeff p) y) := by
  obtain ⟨i,hi⟩ := large_row (show 0 < ‖A‖ by rw [hA]; norm_num)
  rw [hA] at hi
  obtain ⟨j,hj⟩ := direction_exists h₀
  change ‖x-y‖ / 3 ≤ |x j-y j| at hj
  let m := (x j+y j)/2
  let t := (x j-y j)/2
  have ht : |t| ≤ 3/2 := by
    rw [show |t| = |x j-y j| / 2 by simp [t,abs_div]]
    exact div_le_div_of_nonneg_right ((abs_coord_le (x-y) j).trans h₁) zero_le_two
  obtain ⟨a,ha,he⟩ : ∃ a : ℝ, |a| = 1/2 ∧
      a * (2 * Real.sin t * A (axis i)) = |Real.sin t * A (axis i)| := by
    rcases le_total 0 (Real.sin t * A (axis i)) with h|h
    · exact ⟨1/2,by norm_num,by rw [abs_of_nonneg h]; ring⟩
    exact ⟨-(1/2),by norm_num,by rw [abs_of_nonpos h]; ring⟩
  refine ⟨sinusoid i j m a,(sinusoid_norm ..).trans_eq ha,?_⟩
  have ha' := ha.le.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  rw [sinusoid_field i j _ _ ha',sinusoid_field i j _ _ ha',← sub_smul,
    map_smul,smul_eq_mul,show x j - m = t by unfold m t; ring,
    show y j - m = -t by unfold m t; ring,Real.sin_neg]
  refine le_trans ?_ (he.symm.trans (by ring)).le
  rw [abs_mul]
  refine le_trans ?_ (mul_le_mul (sine_lower ht) hi (by norm_num) (abs_nonneg _))
  rw [show |t| = |x j-y j| / 2 by simp [t,abs_div]]
  linarith only [hj]

theorem field_affine {r : Pair} {d : ℝ} (hq : q ∈ cube) (hp : p ∈ cube)
    (hr : r ∈ cube) (he : q = p + d • r) (x : Space) :
    field (coeff q) x = field (coeff p) x + d • field (coeff r) x := by
  ext i
  change (∑ j, term (coeff q i j) (x j)) =
    (∑ j, term (coeff p i j) (x j)) + d * ∑ j, term (coeff r i j) (x j)
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_value hq,coeff_value hp,coeff_value hr,he,map_add,map_smul]
  rfl


theorem robust (hA : ‖A‖ = 1) (h₀ : 0 < ‖x-y‖) (h₁ : ‖x-y‖ ≤ 3) :
    ∃ p : Pair, ∀ q ∈ Metric.ball p (1/10000:ℝ),
      q ∈ cube ∧ ‖x-y‖ / 50 ≤ A (field (coeff q) x - field (coeff q) y) := by
  obtain ⟨p,hp,he⟩ := tuned hA h₀ h₁
  refine ⟨p,fun q hq => ?_⟩
  rw [mem_ball,dist_eq_norm_sub] at hq
  let d : ℝ := 1/10000
  have hd : 0 < d := by unfold d; norm_num
  let r := d⁻¹ • (q-p)
  have hr : r ∈ cube := by
    apply in_cube
    unfold r
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),
      inv_mul_le_iff₀ hd,mul_one]
    exact hq.le
  have hc := in_cube (show ‖q‖ ≤ 1 by linarith only [hq,hp,norm_sub_norm_le q p])
  have h' := in_cube (hp.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have ht : q = p + d • r := by
    unfold r
    rw [smul_inv_smul₀ hd.ne']
    abel
  refine ⟨hc,?_⟩
  have hl := (A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_field_sub_le (coeff r) x y) (norm_nonneg _))
  rw [hA,one_mul,Real.norm_eq_abs] at hl
  rw [field_affine hc h' hr ht,field_affine hc h' hr ht,add_sub_add_comm,
    ← smul_sub,map_add,map_smul,smul_eq_mul]
  unfold d
  linarith only [he,(abs_le.mp hl).1,h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
end
