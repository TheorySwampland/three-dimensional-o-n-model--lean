module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Quad
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Summable

/-! The two-point functions with one or two Laplacians and the deficit form in terms of the
cost of a scale, summable/laplacian.md and summable/average.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open MeasureTheory
open Duration (Window two)
open Infrared (scalarLaplace scalarLaplace_apply)
open Radial (rad lap excess)
open Fourth (green form cube cube_apply cube_nonneg deficit form_le green_charge green_laplace_le
  green_smul green_comm)
open Ratio (IsSource)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric spinSymmetric_of_isotropic)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {l s t : ℕ} {K : ℝ}

theorem excess_nonneg (h : Threshold.BoundaryState β ν) (i j : Fin N) (n : ℕ) :
    0 ≤ excess (charge i j 1 ν) n := ((Energy.base h i j).excess_pos n).le

theorem deficit_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (n : ℕ) :
    0 ≤ deficit i j ν n :=
  Fourth.deficit_nonneg (fun f _ _ hh hk => Fourth.Cone.form_nonneg h hij f hh hk) n

theorem cost_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (s l : ℕ) :
    0 ≤ cost i j ν s l := add_nonneg (excess_nonneg h i j _) (deficit_nonneg h hij _)

theorem excess_le_cost (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (s l : ℕ) :
    excess (charge i j 1 ν) (l - s) ≤ cost i j ν s l :=
  le_add_of_nonneg_right (deficit_nonneg h hij _)

theorem deficit_le_cost (h : Threshold.BoundaryState β ν) (i j : Fin N) (s l : ℕ) :
    deficit i j ν (l + s) ≤ cost i j ν s l := le_add_of_nonneg_left (excess_nonneg h i j _)

theorem pow_sub_div (a : ℝ) (ha : a ≠ 0) (hs : s ≤ l) : a ^ (l - s) = a ^ l / a ^ s := by
  rw [eq_div_iff (pow_ne_zero _ ha), ← pow_add, Nat.sub_add_cancel hs]

/-- The twice inserted function at the distance of the scale. -/
theorem energy_le (h : Threshold.BoundaryState β ν) (i j : Fin N) (hl : s + 6 ≤ l)
    (ht : 2 ^ (l - s - 3) ≤ t) :
    lap (lap (charge i j 1 ν)) (axis t) ≤ 32 ^ s / 32 ^ l * excess (charge i j 1 ν) (l - s) := by
  have hb := (Energy.base h i j).inserted
  have h2 : 2 ≤ 2 ^ (l - s - 3) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  refine (hb.axis_antitone (by omega) ht).trans ?_
  have h1 : 32 ^ (l - s) * lap (lap (charge i j 1 ν)) (axis (2 ^ (l - s - 3))) ≤
      excess (charge i j 1 ν) (l - s) := by
    rw [excess, ite_eq_right (by omega)]
    exact le_add_of_nonneg_left (by positivity)
  rw [pow_sub_div (l := l) (32:ℝ) (by norm_num) (by omega)] at h1
  have hp : (0:ℝ) < 32 ^ l := by positivity
  have hq : (0:ℝ) < 32 ^ s := by positivity
  calc _ = 32 ^ s / 32 ^ l * (32 ^ l / 32 ^ s *
        lap (lap (charge i j 1 ν)) (axis (2 ^ (l - s - 3)))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem laplace_smul (c : ℝ) (f : Window) : scalarLaplace (c • f) = c • scalarLaplace f := by
  ext x
  simp only [scalarLaplace_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Two Laplace windows beyond the distance of the scale. -/
theorem two_laplace (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hl : s + 6 ≤ l) (hK : 0 < K)
    {f g : Window} (hf : ∀ x, |f x| ≤ K * cube (2 ^ (l + 3)) x)
    (hg : ∀ x, |g x| ≤ K * cube (2 ^ (l + 3)) x)
    (hd : ∀ x ∈ f.support, ∀ y ∈ g.support, 2 ^ (l - s - 3) ≤ rad (y - x)) :
    |two i j ν (scalarLaplace f) (scalarLaplace g)| ≤
      K ^ 2 * 2 ^ 31 * 32 ^ s * 2 ^ l * excess (charge i j 1 ν) (l - s) := by
  have hs := spinSymmetric_of_isotropic h.isotropic
  have h2 : 3 ≤ 2 ^ (l - s - 3) := by
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have hn {f : Window} (hf : ∀ x, |f x| ≤ K * cube (2 ^ (l + 3)) x) (x : Site) :
      |(K⁻¹ • f) x| ≤ cube (2 ^ (l + 3)) x := by
    rw [Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hK),
      inv_mul_le_iff₀ hK]
    exact hf x
  have h0 := green_laplace_le (i := i) (j := j) h h2 (hn hf) (hn hg) fun x hx y hy =>
    hd x (Finsupp.support_smul hx) y (Finsupp.support_smul hy)
  have he : two i j ν (scalarLaplace f) (scalarLaplace g) =
      2 * K ^ 2 * green i ν (scalarLaplace (K⁻¹ • f)) (scalarLaplace (K⁻¹ • g)) := by
    rw [two_green hs hij, laplace_smul, laplace_smul, green_smul,
      green_comm (scalarLaplace f) (K⁻¹ • scalarLaplace g), green_smul,
      green_comm (scalarLaplace g) (scalarLaplace f)]
    field_simp
  have h1 := energy_le (t := 2 ^ (l - s - 3)) h i j hl le_rfl
  have hc : (2 * ((2 ^ (l + 3) : ℕ) : ℝ) + 1) ^ 6 ≤ 2 ^ 30 * 64 ^ l := by
    have : 2 * ((2 ^ (l + 3) : ℕ) : ℝ) + 1 ≤ 2 ^ 5 * 2 ^ l := by
      push_cast
      rw [pow_add]
      have : (1:ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
      linarith
    refine (pow_le_pow_left₀ (by positivity) this 6).trans_eq ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm l, pow_mul 2 6 l]
    norm_num
  have hE := excess_nonneg h i j (l - s)
  rw [he, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 2 * K ^ 2 * (2 ^ 30 * 64 ^ l * (32 ^ s / 32 ^ l * excess (charge i j 1 ν) (l - s))) := by
        refine mul_le_mul_of_nonneg_left (h0.trans ?_) (by positivity)
        exact mul_le_mul hc h1 ((Energy.base h i j).inserted.axis_nonneg (by omega)) (by positivity)
    _ = _ := by
        rw [show (64:ℝ) ^ l = 32 ^ l * 2 ^ l by rw [← mul_pow]; norm_num]
        field_simp

/-- A source against one Laplace window beyond the distance of the scale. -/
theorem two_source (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hl : s + 6 ≤ l)
    {r : ℕ} {p f : Window} (hp : IsSource p r) (hK : 0 ≤ K) (hf : ∀ x, |f x| ≤ K)
    (hs : f.support ⊆ box (2 ^ (l + 2)))
    (hd : ∀ x ∈ p.support, ∀ y ∈ f.support, 2 ^ (l - s - 3) ≤ rad (y - x)) :
    two i j ν p (scalarLaplace f) ^ 2 ≤
      K ^ 2 * 2 ^ 37 * 64 ^ s * excess (charge i j 1 ν) (l - s) := by
  have hb := Energy.base h i j
  have hE := excess_nonneg h i j (l - s)
  set t := 2 ^ (l - s - 3) with ht
  have h2 : 2 ≤ t := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have h1 := energy_le (t := t) h i j hl le_rfl
  set M := 750 * 8 * 64 ^ s / 64 ^ l * excess (charge i j 1 ν) (l - s) with hM
  have hM0 : 0 ≤ M := by positivity
  have hV {z : Site} (hz : t ≤ rad z) : |lap (charge i j 1 ν) z| ≤ √M := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ((hb.cross (h2.trans hz)).trans ?_)
    have a1 : lap (lap (charge i j 1 ν)) (axis (rad z)) ≤ _ :=
      (hb.inserted.axis_antitone (by omega) hz).trans h1
    have a2 : charge i j 1 ν (axis (rad z)) ≤ 750 / t := by
      refine (hb.axis_antitone (by omega) hz).trans ((Energy.infrared h i j (by omega)).trans ?_)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact div_le_self (by norm_num) (by exact_mod_cast N.pos)
    refine (mul_le_mul a1 a2 (hb.axis_nonneg (by omega)) (by positivity)).trans_eq ?_
    have ht' : (t:ℝ) = 2 ^ l / 2 ^ s / 8 := by
      rw [ht]
      push_cast
      rw [pow_sub_div (l := l - s) (2:ℝ) (by norm_num) (by omega),
        pow_sub_div (l := l) (2:ℝ) (by norm_num) (by omega)]
      norm_num
    rw [ht', hM, show (64:ℝ) ^ l = 32 ^ l * 2 ^ l by rw [← mul_pow]; norm_num,
      show (64:ℝ) ^ s = 32 ^ s * 2 ^ s by rw [← mul_pow]; norm_num]
    field_simp
  have hcard : ((box (2 ^ (l + 2))).card : ℝ) ≤ 2 ^ 12 * 8 ^ l := by
    rw [Pressure.box_card]
    push_cast
    have : 2 * (2:ℝ) ^ (l + 2) + 1 ≤ 2 ^ 4 * 2 ^ l := by
      rw [pow_add]
      have : (1:ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
      linarith
    refine (pow_le_pow_left₀ (by positivity) this 3).trans_eq ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm l, pow_mul 2 3 l]
    norm_num
  have h0 : |two i j ν p (scalarLaplace f)| ≤ K * (2 ^ 12 * 8 ^ l) * √M := by
    rw [two_green (spinSymmetric_of_isotropic h.isotropic) hij, green_charge h i j]
    simp only [Energy.sum_scalarLaplace, Fourth.lap_shift]
    have hy (x : Site) (hx : x ∈ p.support) :
        |f.sum fun y b => b * lap (charge i j 1 ν) (y - x)| ≤ K * (2 ^ 12 * 8 ^ l) * √M := by
      rw [Finsupp.sum]
      calc _ ≤ ∑ y ∈ f.support, K * √M := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
            rw [abs_mul]
            exact mul_le_mul (hf y) (hV (hd x hx y hy)) (abs_nonneg _) hK
        _ = f.support.card * (K * √M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ 12 * 8 ^ l) * (K * √M) := by
            refine mul_le_mul_of_nonneg_right (le_trans ?_ hcard) (by positivity)
            exact_mod_cast Finset.card_le_card hs
        _ = _ := by ring
    rw [Finsupp.sum]
    calc _ ≤ ∑ x ∈ p.support, p x * (K * (2 ^ 12 * 8 ^ l) * √M) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
          rw [abs_mul, abs_of_nonneg (hp.nonneg x)]
          exact mul_le_mul_of_nonneg_left (hy x hx) (hp.nonneg x)
      _ = _ := by
          rw [← Finset.sum_mul]
          have := hp.total
          rw [Finsupp.sum] at this
          rw [this, one_mul]
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h0 2).trans ?_
  rw [mul_pow, Real.sq_sqrt hM0, hM, show (64:ℝ) ^ l = (8 ^ l) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  have : (0:ℝ) < 8 ^ l := by positivity
  field_simp
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg K) (by positivity : (0:ℝ) ≤ 64 ^ s)) hE]

/-- The deficit form of windows on the box of the scale. -/
theorem form_cost (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {f g u v : Window}
    {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hf : ∀ x, |f x| ≤ a * cube (2 ^ (l + s)) x) (hg : ∀ x, |g x| ≤ b * cube (2 ^ (l + s)) x)
    (hu : ∀ x, |u x| ≤ c * cube (2 ^ (l + s)) x) (hv : ∀ x, |v x| ≤ e * cube (2 ^ (l + s)) x) :
    |form i j ν f g u v| ≤ a * b * c * e * (1024 ^ s * 1024 ^ l) * deficit i j ν (l + s) := by
  refine (form_le (spinSymmetric_of_isotropic h.isotropic)
    (fun f _ _ hh hk => Fourth.Cone.form_nonneg h hij f hh hk) ha hb hc he hf hg hu hv).trans_eq ?_
  rw [deficit, ← pow_add, add_comm s l]
  field_simp

/-- The costs of the same scale are comparable. -/
theorem cost_mono (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {s' : ℕ} (hs : s ≤ s')
    (hl : s' + 6 ≤ l) : cost i j ν s l ≤ 1024 ^ s' * cost i j ν s' l := by
  have hE := excess_nonneg h i j (l - s')
  have hD := deficit_nonneg (ν := ν) h hij (l + s')
  have h1 : excess (charge i j 1 ν) (l - s) ≤ 1024 ^ s' * excess (charge i j 1 ν) (l - s') := by
    have h0 := energy_le (s := s') (t := 2 ^ (l - s - 3)) h i j hl
      (Nat.pow_le_pow_right two_pos (by omega))
    have h4 : ((4:ℝ) ^ (l - s'))⁻¹ ≤ excess (charge i j 1 ν) (l - s') := by
      rw [excess, ite_eq_right (by omega)]
      refine le_add_of_nonneg_right (mul_nonneg (by positivity) ?_)
      refine (Energy.base h i j).inserted.axis_nonneg ?_
      calc 2 * 1 = 2 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
    have h5 : ((4:ℝ) ^ (l - s))⁻¹ ≤ ((4:ℝ) ^ (l - s'))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have h6 : (32:ℝ) ^ (l - s) ≤ 32 ^ l := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have h7 : (32:ℝ) ^ (l - s) * lap (lap (charge i j 1 ν)) (axis (2 ^ (l - s - 3))) ≤
        32 ^ s' * excess (charge i j 1 ν) (l - s') := by
      calc _ ≤ 32 ^ l * (32 ^ s' / 32 ^ l * excess (charge i j 1 ν) (l - s')) :=
            mul_le_mul h6 h0 ((Energy.base h i j).inserted.axis_nonneg (by
              calc 2 * 1 = 2 ^ 1 := rfl
                _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega))) (by positivity)
        _ = _ := by field_simp
    have h8 : (1:ℝ) + 32 ^ s' ≤ 1024 ^ s' ∨ s' = 0 := by
      rcases Nat.eq_zero_or_pos s' with h | h
      · exact .inr h
      · left
        rw [show (1024:ℝ) ^ s' = 32 ^ s' * 32 ^ s' by rw [← mul_pow]; norm_num]
        have : (32:ℝ) ≤ 32 ^ s' := le_self_pow₀ (by norm_num) (by omega)
        nlinarith
    rcases h8 with h8 | h8
    · rw [excess, ite_eq_right (by omega)]
      nlinarith [mul_le_mul_of_nonneg_right h8 hE]
    · obtain rfl : s = s' := by omega
      rw [h8]
      simp
  have h2 : deficit i j ν (l + s) ≤ 1024 ^ s' * deficit i j ν (l + s') := by
    have hc (x : Site) : |cube (2 ^ (l + s)) x| ≤ 1 * cube (2 ^ (l + s')) x := by
      rw [one_mul, abs_of_nonneg (cube_nonneg _ x), cube_apply, cube_apply]
      split_ifs with a b
      · exact le_rfl
      · exact absurd (Ratio.box_mono (Nat.pow_le_pow_right two_pos (by omega)) a) b
      · exact zero_le_one
      · exact le_rfl
    have h0 := (le_abs_self _).trans (form_cost (s := s') (l := l) h hij zero_le_one zero_le_one
      zero_le_one zero_le_one hc hc hc hc)
    rw [deficit, div_le_iff₀ (by positivity)]
    refine h0.trans ?_
    have : (1:ℝ) ≤ 1024 ^ s := one_le_pow₀ (by norm_num)
    rw [pow_add (1024:ℝ) l s]
    have h9 : 0 ≤ 1024 ^ s' * (1024:ℝ) ^ l * deficit i j ν (l + s') := by positivity
    nlinarith
  rw [cost, cost, mul_add]
  exact add_le_add h1 h2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
