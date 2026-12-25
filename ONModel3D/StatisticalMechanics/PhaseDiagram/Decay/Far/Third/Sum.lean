module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Reading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Record

/-! The sum of the losses of three double labels over their positions in a box. The
exponent `5 / 4` of one loss is below `3 / 2`, so two of them at one distance are summable,
arrival/integral.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Finset
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)

/-- A radial sum over a box. -/
theorem box_radial {g : ℕ → ℝ} (hg : ∀ u, 0 ≤ g u) (T : ℕ) :
    ∑ z ∈ box T, g (radius z) ≤ 26 * ∑ u ∈ range (T + 1), (1 + (u:ℝ)) ^ 2 * g u := by
  induction T with
  | zero =>
    have h1 (z : Site) (hz : z ∈ box 0) : g (radius z) = g 0 := by
      rw [Nat.le_zero.mp (radius_le.mpr hz)]
    rw [sum_congr rfl h1, sum_const, Pressure.box_card]
    have := hg 0
    simp only [mul_zero, zero_add, one_pow, one_smul, sum_range_one, Nat.cast_zero, add_zero, one_mul]
    linarith
  | succ T ih =>
    have hsub : box T ⊆ box (T + 1) := Ratio.box_mono (Nat.le_succ T)
    have h1 (z : Site) (hz : z ∈ box (T + 1) \ box T) : g (radius z) = g (T + 1) := by
      obtain ⟨h2, h3⟩ := mem_sdiff.mp hz
      have h4 := radius_le.mpr h2
      have h5 : ¬ radius z ≤ T := fun h => h3 (radius_le.mp h)
      rw [show radius z = T + 1 by omega]
    rw [← sum_sdiff hsub, sum_congr rfl h1, sum_const, card_sdiff_of_subset hsub, Pressure.box_card,
      Pressure.box_card, nsmul_eq_mul, sum_range_succ _ (T + 1)]
    refine (add_le_add (b := 26 * ((1 + ((T + 1 : ℕ) : ℝ)) ^ 2 * g (T + 1))) ?_ ih).trans_eq (by ring)
    have h2 : (2 * T + 1) ^ 3 ≤ (2 * (T + 1) + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [Nat.cast_sub h2, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hg _)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) T]

/-- The loss of a double label at a separation. -/
def loss (R d : ℕ) : ℝ := (4 * (R:ℝ) / d) ^ (5 / 4 : ℝ)

theorem loss_nonneg (R d : ℕ) : 0 ≤ loss R d := Real.rpow_nonneg (by positivity) _

theorem one_le_loss {R d : ℕ} (hd : 1 ≤ d) (h : d ≤ 4 * R) : 1 ≤ loss R d := by
  refine Real.one_le_rpow ?_ (by norm_num)
  rw [one_le_div (by exact_mod_cast hd)]
  exact_mod_cast h

/-- The square of the loss is summable over the box of the differences. -/
theorem loss_square_sum : ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
    ∑ z ∈ box (2 * R), loss R (max 1 (radius z)) ^ 2 ≤ C * (R:ℝ) ^ 3 := by
  refine ⟨26 * (9 * 32 * 8), by norm_num, fun R hR => ?_⟩
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hsq (u : ℕ) (hu : 1 ≤ u) (huR : u ≤ 2 * R) : loss R (max 1 u) ^ 2 ≤
      32 * ((((2 * R : ℕ) : ℝ) / u) ^ 2 * √(((2 * R : ℕ) : ℝ) / u)) := by
    have hu' : (0:ℝ) < u := by exact_mod_cast hu
    set x := ((2 * R : ℕ) : ℝ) / u with hx
    have hx1 : 1 ≤ x := by rw [hx, one_le_div hu']; exact_mod_cast huR
    have e1 : 4 * (R:ℝ) / ((max 1 u : ℕ) : ℝ) = 2 * x := by
      rw [max_eq_right hu, hx]; push_cast; ring
    rw [loss, e1, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have h1 := Deficit.Source.power_le (ρ := 5 / 4) (by norm_num) (x := 2 * x) (by linarith)
    have e2 : (5 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 2 * (5 / 4) := by norm_num
    rw [e2]
    refine h1.trans ?_
    have h2 : √(2 * x) ≤ 2 * √x := by
      rw [Real.sqrt_mul (by norm_num)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h3 := Real.sqrt_nonneg x
    calc (2 * x) ^ 2 * √(2 * x) ≤ (2 * x) ^ 2 * (2 * √x) := by gcongr
      _ = 8 * (x ^ 2 * √x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h0 : loss R (max 1 0) ^ 2 ≤ 32 * ((2 * R : ℕ) : ℝ) ^ 3 := by
    have h1 := hsq 1 le_rfl (by omega)
    rw [max_self] at h1
    rw [show max 1 0 = 1 by rfl]
    refine h1.trans ?_
    rw [Nat.cast_one, div_one]
    set y := ((2 * R : ℕ) : ℝ)
    have hy : 1 ≤ y := by simp only [y]; push_cast; linarith
    have h2 : √y ≤ y := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    nlinarith [sq_nonneg y]
  refine (box_radial (g := fun u => loss R (max 1 u) ^ 2) (fun u => sq_nonneg _) (2 * R)).trans ?_
  have h1 := Deficit.Source.shell_sum (a := fun u => loss R (max 1 u) ^ 2) (A := 32) (R := 2 * R)
    (by norm_num) h0 hsq
  refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (le_of_eq ?_)
  push_cast; ring

theorem sum_translate (f : Site → ℝ) (hf : ∀ z, 0 ≤ f z) {R : ℕ} {y : Site} (hy : y ∈ box R) :
    ∑ x ∈ box R, f (x - y) ≤ ∑ z ∈ box (2 * R), f z := by
  rw [← sum_image (s := box R) (g := fun x => x - y) (f := f) fun a _ b _ h => sub_left_injective h]
  refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hf z
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  rw [two_mul]
  exact sub_mem_box hx hy

theorem loss_gap (R : ℕ) (x : Fin 3 → Site) (k : Fin 3) : loss R (gap x k) ≤
    max (loss R (max 1 (radius (x k - x (k + 1))))) (loss R (max 1 (radius (x k - x (k + 2))))) := by
  have h : gap x k = max 1 (radius (x k - x (k + 1))) ∨ gap x k = max 1 (radius (x k - x (k + 2))) := by
    rw [gap]
    rcases min_choice (radius (x k - x (k + 1))) (radius (x k - x (k + 2))) with h | h <;>
      rw [h] <;> simp
  rcases h with h | h <;> rw [h]
  exacts [le_max_left _ _, le_max_right _ _]

theorem max_product {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    max a c * max b a * max c b ≤ a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a + c ^ 2 * b := by
  have h1 : 0 ≤ a ^ 2 * b := by positivity
  have h2 : 0 ≤ a ^ 2 * c := by positivity
  have h3 : 0 ≤ b ^ 2 * a := by positivity
  have h4 : 0 ≤ b ^ 2 * c := by positivity
  have h5 : 0 ≤ c ^ 2 * a := by positivity
  have h6 : 0 ≤ c ^ 2 * b := by positivity
  rcases le_total a c with hac | hac <;> rcases le_total b a with hba | hba <;>
    rcases le_total c b with hcb | hcb <;>
    simp only [max_eq_left, max_eq_right, hac, hba, hcb] <;> nlinarith

/-- The losses of three double labels over all their positions. -/
theorem loss_sum : ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
    ∑ x ∈ box R, ∑ y ∈ box R, ∑ q ∈ box R, ∏ k, loss R (gap ![x, y, q] k) ≤ C * (R:ℝ) ^ 9 := by
  obtain ⟨C, hC, h⟩ := loss_square_sum
  refine ⟨6 * (27 * (C * C)), by positivity, fun R hR => ?_⟩
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  set φ : Site → ℝ := fun z => loss R (max 1 (radius z)) with hφ
  have h0 (z : Site) : 0 ≤ φ z := loss_nonneg _ _
  have hs (z : Site) : φ (-z) = φ z := by simp only [hφ, Growth.radius_neg]
  have hone (z : Site) (hz : z ∈ box (2 * R)) : 1 ≤ φ z :=
    one_le_loss (le_max_left _ _) (max_le (by omega) ((radius_le.mpr hz).trans (by omega)))
  set T := ∑ z ∈ box (2 * R), φ z ^ 2
  have hT : T ≤ C * (R:ℝ) ^ 3 := h R hR
  have hT0 : 0 ≤ T := sum_nonneg fun z _ => sq_nonneg _
  have hT1 : ∑ z ∈ box (2 * R), φ z ≤ T := sum_le_sum fun z hz => by
    have := hone z hz; nlinarith
  -- the sum of one square and one simple loss along a path of the three sites
  have hcard : ((box R).card : ℝ) ≤ 27 * (R:ℝ) ^ 3 := by
    rw [Pressure.box_card]; push_cast
    calc (2 * (R:ℝ) + 1) ^ 3 ≤ (3 * R) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = _ := by ring
  have path : ∑ y ∈ box R, (∑ x ∈ box R, φ (x - y) ^ 2) * ∑ q ∈ box R, φ (q - y) ≤
      27 * (R:ℝ) ^ 3 * (T * T) := by
    calc _ ≤ ∑ _y ∈ box R, T * T := by
          refine sum_le_sum fun y hy => mul_le_mul (sum_translate (fun z => φ z ^ 2) (fun z => sq_nonneg _) hy)
            ((sum_translate φ h0 hy).trans hT1) (sum_nonneg fun _ _ => h0 _) hT0
      _ = ((box R).card : ℝ) * (T * T) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (mul_nonneg hT0 hT0)
  have hTT : T * T ≤ C * C * (R:ℝ) ^ 6 := (mul_le_mul hT hT hT0 (by positivity)).trans_eq (by ring)
  have hP : 27 * (R:ℝ) ^ 3 * (T * T) ≤ 27 * (C * C) * (R:ℝ) ^ 9 :=
    (mul_le_mul_of_nonneg_left hTT (by positivity)).trans_eq (by ring)
  have hpt (x y q : Site) : ∏ k, loss R (gap ![x, y, q] k) ≤
      φ (x - y) ^ 2 * φ (y - q) + φ (x - y) ^ 2 * φ (q - x) + φ (y - q) ^ 2 * φ (x - y) +
        φ (y - q) ^ 2 * φ (q - x) + φ (q - x) ^ 2 * φ (x - y) + φ (q - x) ^ 2 * φ (y - q) := by
    have g0 := loss_gap R ![x, y, q] 0
    have g1 := loss_gap R ![x, y, q] 1
    have g2 := loss_gap R ![x, y, q] 2
    have e (z z' : Site) : loss R (max 1 (radius (z - z'))) = φ (z - z') := rfl
    have c0 : loss R (gap ![x, y, q] 0) ≤ max (φ (x - y)) (φ (q - x)) := by
      rw [← hs (q - x), neg_sub]; exact g0
    have c1 : loss R (gap ![x, y, q] 1) ≤ max (φ (y - q)) (φ (x - y)) := by
      rw [← hs (x - y), neg_sub]; exact g1
    have c2 : loss R (gap ![x, y, q] 2) ≤ max (φ (q - x)) (φ (y - q)) := by
      rw [← hs (y - q), neg_sub]; exact g2
    rw [Fin.prod_univ_three]
    refine le_trans ?_ (max_product (h0 (x - y)) (h0 (y - q)) (h0 (q - x)))
    exact mul_le_mul (mul_le_mul c0 c1 (loss_nonneg _ _) (le_max_of_le_left (h0 _))) c2 (loss_nonneg _ _)
      (mul_nonneg (le_max_of_le_left (h0 _)) (le_max_of_le_left (h0 _)))
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun q _ => hpt x y q).trans ?_
  simp only [sum_add_distrib]
  -- the six paths, each with its middle site outside
  have p1 : ∑ x ∈ box R, ∑ y ∈ box R, ∑ q ∈ box R, φ (x - y) ^ 2 * φ (y - q) ≤ 27 * (C * C) * (R:ℝ) ^ 9 := by
    rw [sum_comm]
    refine (sum_le_sum fun y _ => le_of_eq ?_).trans (path.trans hP)
    rw [sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun q _ => by rw [← hs (y - q), neg_sub]
  have p2 : ∑ x ∈ box R, ∑ y ∈ box R, ∑ q ∈ box R, φ (x - y) ^ 2 * φ (q - x) ≤ 27 * (C * C) * (R:ℝ) ^ 9 := by
    refine (sum_le_sum fun x _ => le_of_eq ?_).trans (path.trans hP)
    rw [sum_mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun q _ => by rw [← hs (x - y), neg_sub]
  have p3 : ∑ x ∈ box R, ∑ y ∈ box R, ∑ q ∈ box R, φ (y - q) ^ 2 * φ (x - y) ≤ 27 * (C * C) * (R:ℝ) ^ 9 := by
    rw [sum_comm]
    refine (sum_le_sum fun y _ => le_of_eq ?_).trans (path.trans hP)
    rw [sum_mul_sum, sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun q _ => by rw [← hs (y - x), neg_sub]
  have p4 : ∑ x ∈ box R, ∑ y ∈ box R, ∑ q ∈ box R, φ (y - q) ^ 2 * φ (q - x) ≤ 27 * (C * C) * (R:ℝ) ^ 9 := by
    have e1 : ∑ x ∈ box R, ∑ y ∈ box R, ∑ q ∈ box R, φ (y - q) ^ 2 * φ (q - x) =
        ∑ q ∈ box R, ∑ y ∈ box R, ∑ x ∈ box R, φ (y - q) ^ 2 * φ (q - x) := by
      rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
      exact sum_congr rfl fun q _ => sum_comm
    rw [e1]
    refine (sum_le_sum fun q _ => le_of_eq ?_).trans (path.trans hP)
    rw [sum_mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [← hs (q - x), neg_sub]
  have p5 : ∑ x ∈ box R, ∑ y ∈ box R, ∑ q ∈ box R, φ (q - x) ^ 2 * φ (x - y) ≤ 27 * (C * C) * (R:ℝ) ^ 9 := by
    refine (sum_le_sum fun x _ => le_of_eq ?_).trans (path.trans hP)
    rw [sum_mul_sum, sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun y _ => by rw [← hs (x - y), neg_sub]
  have p6 : ∑ x ∈ box R, ∑ y ∈ box R, ∑ q ∈ box R, φ (q - x) ^ 2 * φ (y - q) ≤ 27 * (C * C) * (R:ℝ) ^ 9 := by
    have e1 : ∑ x ∈ box R, ∑ y ∈ box R, ∑ q ∈ box R, φ (q - x) ^ 2 * φ (y - q) =
        ∑ q ∈ box R, ∑ x ∈ box R, ∑ y ∈ box R, φ (q - x) ^ 2 * φ (y - q) := by
      rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    rw [e1]
    refine (sum_le_sum fun q _ => le_of_eq ?_).trans (path.trans hP)
    rw [sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [← hs (q - x), neg_sub]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
