module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Shell

/-!
# Uniform covariance sums for Schwartz samples

The row at any site is split at one physical unit. Near the row
center a shell sum suffices. Outside the unit box use the total
Schwartz mass, independent of the size of the cutoff.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

open OrderedPhase

variable {q : ℕ} {V : Finset Site} {p : Site → ℝ} {f : SpinTest 1}

/-- A finite positive sample dominated by the absolute test. -/
structure Sample (V : Finset Site) (q : ℕ) (p : Site → ℝ) : Prop where
  nonneg : ∀ i ∈ V, 0 ≤ p i
  one : ∀ i ∈ V, p i ≤ 1
  mass : ∑ i ∈ V, p i ≤ sampleConstant * (q : ℝ) ^ 3

theorem sample_of_le (hq : 1 ≤ q) (hf : sampleSeminorm 1 f ≤ 1)
    (hp : ∀ i ∈ V, 0 ≤ p i) (hle : ∀ i ∈ V, p i ≤ |f (point q i) 0|) : Sample V q p := by
  have hs (i : Site) (hi : i ∈ V) : p i ≤ ‖f (point q i)‖ := by
    refine (hle i hi).trans ?_
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  refine ⟨hp, fun i hi => (hs i hi).trans ((norm_le_sampleSeminorm f _).trans hf), ?_⟩
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  let R : Scale := ⟨q, zero_lt_one.trans_le hq'⟩
  refine (Finset.sum_le_sum hs).trans ((sum_norm_sample_le (R := R) hq' f V).trans ?_)
  exact mul_le_of_le_one_right (mul_nonneg sampleConstant_pos.le (by positivity)) hf

private theorem row_aux (h : Sample V q p) (i : Site) (w : Site → ℝ)
    (hw : ∀ x, 0 ≤ w x) (A : ℝ) (hA : ∀ x, x ∉ box q → w x ≤ A) (hp : 0 ≤ A) :
    ∑ j ∈ V, p j * w (i-j) ≤ (∑ x ∈ box q, w x) + sampleConstant * (q : ℝ)^3 * A := by
  let W := V.filter fun j => i-j ∈ box q
  have hw' : W ⊆ V := Finset.filter_subset _ _
  have hnear : ∑ j ∈ W, p j * w (i-j) ≤ ∑ x ∈ box q, w x := by
    have hh : Set.InjOn (fun j => i-j) (W : Set Site) :=
      fun _ _ _ _ he => sub_right_injective he
    have hi : W.image (fun j => i-j) ⊆ box q := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hj).2
    refine (Finset.sum_le_sum (s := W) fun j hj =>
      mul_le_of_le_one_left (hw (i-j)) (h.one j (hw' hj))).trans ?_
    rw [← Finset.sum_image (f := w) hh]
    exact Finset.sum_le_sum_of_subset_of_nonneg hi fun j _ _ => hw j
  rw [← Finset.sum_sdiff hw', add_comm]
  refine add_le_add hnear ?_
  have hfar (j) (hj : j ∈ V \ W) : p j * w (i-j) ≤ p j * A := by
    have hj' := Finset.mem_sdiff.mp hj
    exact mul_le_mul_of_nonneg_left (hA _ (fun hm =>
      hj'.2 (Finset.mem_filter.mpr ⟨hj'.1, hm⟩))) (h.nonneg j hj'.1)
  refine (Finset.sum_le_sum hfar).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun j hj _ =>
      h.nonneg j hj).trans h.mass) hp

def rowConstant : ℝ := 104 + sampleConstant

theorem rowConstant_pos : 0 < rowConstant := add_pos (by norm_num) sampleConstant_pos

variable (hq : 1 ≤ q)

include hq in
theorem Sample.row (h : Sample V q p) (i : Site) :
    ∑ j ∈ V, p j * contactWeight (i-j) ≤ rowConstant * (q : ℝ)^2 := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hpos := zero_lt_one.trans_le hq'
  have hfar (x) (hx : x ∉ box q) : contactWeight x ≤ (q : ℝ)⁻¹ :=
    inv_anti₀ hpos (le_add_of_nonneg_of_le zero_le_one
      (le_of_not_ge (mt mem_box_norm.mpr hx)))
  refine (row_aux h i _ contactWeight_nonneg _ hfar (by positivity)).trans ?_
  rw [rowConstant, add_mul]
  refine add_le_add ((contactWeight_box q).trans ?_) ?_
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (show (q : ℝ) + 1 ≤ 2 * q by linarith) 2) (by norm_num : (0 : ℝ) ≤ 26)).trans_eq ?_
    ring
  · exact le_of_eq (by field_simp)

include hq in
theorem Sample.square_row (h : Sample V q p) (i : Site) :
    ∑ j ∈ V, p j * (contactWeight (i-j))^2 ≤ rowConstant * (q : ℝ) := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hpos := zero_lt_one.trans_le hq'
  have hfar (x) (hx : x ∉ box q) : (contactWeight x)^2 ≤ ((q : ℝ)⁻¹)^2 :=
    pow_le_pow_left₀ (contactWeight_nonneg _) (inv_anti₀ hpos
      (le_add_of_nonneg_of_le zero_le_one (le_of_not_ge (mt mem_box_norm.mpr hx)))) _
  refine (row_aux h i (fun x => (contactWeight x)^2) (fun _ => sq_nonneg _) _ hfar
    (by positivity)).trans ?_
  rw [rowConstant, add_mul]
  refine add_le_add ((Longitudinal.contactWeight_sq_box q).trans ?_) ?_
  · linarith
  · exact le_of_eq (by field_simp)

/-- The coefficient multiplying each sampled test in physical units. -/
def scale (q : ℕ) : ℝ := (q : ℝ) ^ (-(5 / 2 : ℝ))

theorem scale_nonneg (q : ℕ) : 0 ≤ scale q := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem scale_square (q : ℕ) : scale q ^ 2 = ((q : ℝ)^5)⁻¹ := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg q)]
  norm_num [Real.rpow_neg (Nat.cast_nonneg q)]

private theorem energy_aux (h : Sample V q p) (w : Site → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hr : ∀ i : Site, ∑ j ∈ V, p j * w (i - j) ≤ A) :
    ∑ i ∈ V, ∑ j ∈ V, (scale q * p i) * (scale q * p j) * w (i-j) ≤
      ((q : ℝ)^5)⁻¹ * (sampleConstant * (q : ℝ)^3) * A := by
  have he (i : Site) (hi : i ∈ V) :
      ∑ j ∈ V, (scale q * p i) * (scale q * p j) * w (i-j) ≤
        ((q : ℝ)^5)⁻¹ * p i * A := by
    rw [← scale_square]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr i)
      (mul_nonneg (sq_nonneg (scale q)) (h.nonneg i hi)))
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by ring)
  refine (Finset.sum_le_sum he).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.mass (by positivity)) hA

include hq in
theorem Sample.energy (h : Sample V q p) :
    ∑ i ∈ V, ∑ j ∈ V, (scale q * p i) * (scale q * p j) * contactWeight (i-j) ≤
      sampleConstant * rowConstant := by
  have hpos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  refine (energy_aux h contactWeight
    (mul_nonneg rowConstant_pos.le (sq_nonneg _)) (h.row hq)).trans_eq ?_
  field_simp

include hq in
theorem Sample.energy_square (h : Sample V q p) :
    ∑ i ∈ V, ∑ j ∈ V, (scale q * p i) * (scale q * p j) * (contactWeight (i-j))^2 ≤
      sampleConstant * rowConstant / q := by
  have hpos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  refine (energy_aux h (fun x => (contactWeight x)^2)
    (mul_nonneg rowConstant_pos.le hpos.le) (h.square_row hq)).trans_eq ?_
  field_simp

include hq in
theorem Sample.square (h : Sample V q p) :
    ∑ i ∈ V, (scale q * p i)^2 ≤ sampleConstant := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hpos := zero_lt_one.trans_le hq'
  simp only [mul_pow, scale_square, ← Finset.mul_sum]
  rw [inv_mul_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum (s := V) fun i hi =>
    pow_le_of_le_one (h.nonneg i hi) (h.one i hi) (by decide : (2 : ℕ) ≠ 0)).trans
    (h.mass.trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq' (by decide : 3 ≤ 5))
    sampleConstant_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
