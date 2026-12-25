module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Angle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Odd

/-! Unit vectors on a circle orthogonal to `e i` for which all weights `edge` of finitely many
points in a box are bounded above and below, and bounds for the pairing sums. This needs at
least three colours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Function Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_empty pairSum_nonneg)

variable {N : ℕ+} {i j m : Fin N} {n : ℕ}

/-- The unit vector with the angle `θ` in the plane of `j` and `m`. -/
def turned (j m : Fin N) (θ : ℝ) (a : Fin N) : ℝ :=
  if a = j then Real.cos θ else if a = m then Real.sin θ else 0

theorem turned_dot (hj : j ≠ i) (hm : m ≠ i) (hjm : j ≠ m) (θ φ : ℝ) :
    ∑ a ∈ Finset.univ.erase i, turned j m θ a * turned j m φ a = Real.cos (θ - φ) := by
  have h1 : ({j, m} : Finset (Fin N)) ⊆ Finset.univ.erase i := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
    · rw [Finset.mem_singleton.mp ha]
      exact Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩
  rw [← Finset.sum_subset h1 fun a _ ha => ?_, Finset.sum_pair hjm]
  · simp only [turned, ite_true, ite_eq_right hjm.symm, Real.cos_sub]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp only [turned, ite_eq_right ha.1, ite_eq_right ha.2, zero_mul]

theorem turned_unit (hj : j ≠ i) (hm : m ≠ i) (hjm : j ≠ m) (θ : ℝ) :
    ∑ a ∈ Finset.univ.erase i, turned j m θ a ^ 2 = 1 := by
  simp only [sq]
  rw [turned_dot hj hm hjm, sub_self, Real.cos_zero]

/-- Directions for which all weights are comparable to one, and a further direction which is
far from all of them. -/
theorem exists_direction (hj : j ≠ i) (hm : m ≠ i) (hjm : j ≠ m) (n : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ p : Fin n → Space, (∀ k l, k ≠ l → p k ≠ p l) →
      (∀ k l, ‖p k - p l‖ ≤ L) → ∃ (f : Fin n → Fin N → ℝ) (g : Fin N → ℝ),
        (∀ k, ∑ a ∈ Finset.univ.erase i, f k a ^ 2 = 1) ∧ ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1 ∧
        (∀ k, 1 ≤ skew i g (f k)) ∧
        ∀ k l, k ≠ l → c ≤ edge i f p k l ∧ edge i f p k l ≤ C := by
  obtain ⟨c, C, hc, hc1, hC, h⟩ := exists_angle n
  have hL0 : 0 < L := by linarith
  have hC0 : 0 < C := by linarith
  have hsL : 0 < √L := Real.sqrt_pos.mpr hL0
  set s := 1 / (C * √L) with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 * C ^ 2 * L = 1 := by
    rw [hs, div_pow, mul_pow, Real.sq_sqrt hL0.le]
    field_simp
  have hc' : 0 < 2 / Real.pi ^ 2 * (s * c) ^ 2 := by positivity
  refine ⟨min 1 (2 / Real.pi ^ 2 * (s * c) ^ 2), 1, lt_min one_pos hc', min_le_left _ _, le_rfl,
    fun p hp hd => ?_⟩
  obtain ⟨θ, hθ⟩ := h p hp fun k l hkl => dist_pos.mpr (hp k l hkl)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => turned j m 0, turned j m 0, fun _ => turned_unit hj hm hjm _,
      turned_unit hj hm hjm _, fun k => k.elim0, fun k => k.elim0⟩
  have hb (k l : Fin n) : |s * θ k - s * θ l| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos hs0]
    have h1 : √(dist (p k) (p l)) ≤ √L := Real.sqrt_le_sqrt (by rw [dist_eq_norm]; exact hd k l)
    calc s * |θ k - θ l| ≤ s * (C * √L) := mul_le_mul_of_nonneg_left
          ((hθ k l).2.trans (mul_le_mul_of_nonneg_left h1 hC0.le)) hs0.le
      _ = 1 := by rw [hs]; field_simp
  refine ⟨fun k => turned j m (s * θ k), turned j m (s * θ ⟨0, hn⟩ + Real.pi),
    fun k => turned_unit hj hm hjm _, turned_unit hj hm hjm _, fun k => ?_, fun k l hkl => ?_⟩
  · rw [skew, turned_dot hj hm hjm, show s * θ ⟨0, hn⟩ + Real.pi - s * θ k =
      s * θ ⟨0, hn⟩ - s * θ k + Real.pi by ring, Real.cos_add_pi]
    have h1 := hb ⟨0, hn⟩ k
    have h2 := Real.one_sub_sq_div_two_le_cos (x := s * θ ⟨0, hn⟩ - s * θ k)
    have h3 := (sq_le_one_iff_abs_le_one _).mpr h1
    linarith
  · have hd0 : 0 < ‖p k - p l‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hp k l hkl))
    have h1 : (s * θ k - s * θ l) ^ 2 = s ^ 2 * |θ k - θ l| ^ 2 := by rw [sq_abs]; ring
    obtain ⟨h2, h3⟩ := hθ k l
    rw [dist_eq_norm] at h2 h3
    have h4 : c ^ 2 * ‖p k - p l‖ ≤ |θ k - θ l| ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2 2
      rwa [mul_pow, Real.sq_sqrt hd0.le] at this
    have h5 : |θ k - θ l| ^ 2 ≤ C ^ 2 * ‖p k - p l‖ := by
      have := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rwa [mul_pow, Real.sq_sqrt hd0.le] at this
    rw [edge, skew, turned_dot hj hm hjm, ← div_eq_mul_inv]
    constructor
    · refine (min_le_right _ _).trans ?_
      rw [le_div_iff₀ hd0]
      have h6 := Real.cos_le_one_sub_mul_cos_sq (x := s * θ k - s * θ l)
        ((hb k l).trans (by linarith [Real.pi_gt_three]))
      rw [h1] at h6
      have h7 : 2 / Real.pi ^ 2 * (s * c) ^ 2 * ‖p k - p l‖ ≤
          2 / Real.pi ^ 2 * (s ^ 2 * |θ k - θ l| ^ 2) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
      linarith
    · rw [div_le_iff₀ hd0, one_mul]
      have h6 := Real.one_sub_sq_div_two_le_cos (x := s * θ k - s * θ l)
      rw [h1] at h6
      have h7 : s ^ 2 * |θ k - θ l| ^ 2 ≤ ‖p k - p l‖ := by
        calc _ ≤ s ^ 2 * (C ^ 2 * ‖p k - p l‖) := mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = (s ^ 2 * C ^ 2) * ‖p k - p l‖ := by ring
          _ ≤ 1 * ‖p k - p l‖ := by
              refine mul_le_mul_of_nonneg_right ?_ hd0.le
              calc s ^ 2 * C ^ 2 ≤ s ^ 2 * C ^ 2 * L := le_mul_of_one_le_right (by positivity) hL
                _ = 1 := hs2
          _ = _ := one_mul _
      linarith

variable {κ : Type} [LinearOrder κ] {V : κ → κ → ℝ} {c C : ℝ}

/-- Pairing sums of an even number of elements are bounded below. -/
theorem pairSum_lower (hV : ∀ a b, V a b = V b a) (h0 : ∀ a b, 0 ≤ V a b) (hc : 0 ≤ c)
    (hcV : ∀ a b, a ≠ b → c ≤ V a b) (a : ℕ) (t : Finset κ) (ht : t.card = 2 * a) :
    c ^ a ≤ pairSum V t := by
  induction a generalizing t with
  | zero =>
    have h1 : t = ∅ := Finset.card_eq_zero.mp (by simpa using ht)
    rw [h1, pairSum_empty, pow_zero]
  | succ a ih =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    have h1 : (t.erase x).card = 2 * a + 1 := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (t.erase x).card)
    have h2 : ((t.erase x).erase y).card = 2 * a := by rw [Finset.card_erase_of_mem hy]; omega
    rw [pairSum_expand hV t hx, pow_succ']
    refine le_trans ?_ (Finset.single_le_sum (f := fun y => V x y * pairSum V ((t.erase x).erase y))
      (fun y _ => mul_nonneg (h0 x y) (pairSum_nonneg h0 _)) hy)
    exact mul_le_mul (hcV x y (Finset.ne_of_mem_erase hy).symm) (ih _ h2) (pow_nonneg hc _) (h0 x y)

/-- Pairing sums are bounded above. -/
theorem pairSum_upper (hV : ∀ a b, V a b = V b a) (h0 : ∀ a b, 0 ≤ V a b) (hC : 1 ≤ C)
    (hCV : ∀ a b, V a b ≤ C) (M : ℕ) (t : Finset κ) (ht : t.card ≤ M) :
    pairSum V t ≤ (C * (M + 1)) ^ M := by
  induction M generalizing t with
  | zero =>
    have h1 : t = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h1, pairSum_empty, pow_zero]
  | succ M ih =>
    have h1 : (1 : ℝ) ≤ C * (M + 1) := by
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      nlinarith
    have h2 : C * ((M : ℝ) + 1) ≤ C * ((M + 1 : ℕ) + 1) := by push_cast; nlinarith
    rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [pairSum_empty]
      exact one_le_pow₀ (h1.trans h2)
    rw [pairSum_expand hV t hx, pow_succ']
    have h3 : ∀ y ∈ t.erase x, V x y * pairSum V ((t.erase x).erase y) ≤
        C * (C * ((M + 1 : ℕ) + 1)) ^ M := fun y hy => by
      have h4 : ((t.erase x).erase y).card ≤ M := by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
        omega
      exact mul_le_mul (hCV x y) ((ih _ h4).trans (pow_le_pow_left₀ (by linarith) h2 M))
        (pairSum_nonneg h0 _) (by linarith)
    refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
    have h5 : ((t.erase x).card : ℝ) ≤ (M + 1 : ℕ) + 1 := by
      have := (Finset.card_erase_le (s := t) (a := x)).trans ht
      exact_mod_cast this.trans (Nat.le_succ _)
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_right h5 (by linarith)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
