module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Model
public import Mathlib.MeasureTheory.Integral.Gamma

/-! Concentration of the squared amplitudes at the fractions of the occupied slots,
uniformly in the set of slots, unmarked/extra/weak.md on the reading of the actual
times from the numbers of slots. The amplitudes are read against a product majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot

open Filter MeasureTheory
open FixedCenter.Large.Wick Stiffness.Predict
open scoped Topology

theorem integrable_gauss (p : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable fun r : ℝ => |r| ^ p * Real.exp (-b * r ^ 2) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := p)
    (by linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)])).norm
  refine h.congr (.of_forall fun r => ?_)
  simp only [Real.rpow_natCast, norm_mul, norm_pow, Real.norm_eq_abs, Real.abs_exp]

/-- One integration by parts for the absolute moments. -/
theorem gauss_step (p : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ r : ℝ, |r| ^ (p + 2) * Real.exp (-b * r ^ 2) =
      (p + 1) / (2 * b) * ∫ r : ℝ, |r| ^ p * Real.exp (-b * r ^ 2) := by
  have h (n : ℕ) : ∫ r : ℝ, |r| ^ n * Real.exp (-b * r ^ 2) =
      b ^ (-((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
    have h1 := integral_comp_abs (f := fun r : ℝ => r ^ n * Real.exp (-b * r ^ 2))
    simp only [sq_abs] at h1
    have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := n) (b := b) two_pos
      (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hb
    simp only [Real.rpow_natCast, Real.rpow_two] at h2
    rw [h1, h2]
    ring
  have hp : (0:ℝ) < ((p : ℝ) + 1) / 2 := by positivity
  rw [h, h, show ((p + 2 : ℕ) : ℝ) + 1 = (p : ℝ) + 1 + 2 by push_cast; ring,
    show ((p : ℝ) + 1 + 2) / 2 = ((p : ℝ) + 1) / 2 + 1 by ring, Real.Gamma_add_one hp.ne',
    show -((p : ℝ) + 1 + 2) / 2 = -((p : ℝ) + 1) / 2 - 1 by ring, Real.rpow_sub_one hb.ne']
  field_simp

/-- The mean square of the distance of the squared amplitude from `q`. -/
theorem gauss_square (p : ℕ) {b : ℝ} (hb : 0 < b) (q : ℝ) :
    ∫ r : ℝ, (r ^ 2 - q) ^ 2 * (|r| ^ p * Real.exp (-b * r ^ 2)) =
      (((p + 1) / (2 * b) - q) ^ 2 + (p + 1) / (2 * b) / b) *
        ∫ r : ℝ, |r| ^ p * Real.exp (-b * r ^ 2) := by
  have h (r : ℝ) : (r ^ 2 - q) ^ 2 * (|r| ^ p * Real.exp (-b * r ^ 2)) =
      |r| ^ (p + 2 + 2) * Real.exp (-b * r ^ 2) - 2 * q * (|r| ^ (p + 2) * Real.exp (-b * r ^ 2)) +
        q ^ 2 * (|r| ^ p * Real.exp (-b * r ^ 2)) := by
    rw [← sq_abs r]
    ring
  have i4 := integrable_gauss (p + 2 + 2) hb
  have i2 := (integrable_gauss (p + 2) hb).const_mul (2 * q)
  have i0 := (integrable_gauss p hb).const_mul (q ^ 2)
  simp only [h]
  rw [integral_add (f := fun r => |r| ^ (p + 2 + 2) * Real.exp (-b * r ^ 2) -
      2 * q * (|r| ^ (p + 2) * Real.exp (-b * r ^ 2))) (i4.sub i2) i0, integral_sub i4 i2,
    integral_const_mul, integral_const_mul, gauss_step (p + 2) hb, gauss_step p hb]
  push_cast
  field_simp
  ring

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}

/-- The product majorant of the partition functions. -/
def major (N : ℕ+) (l : ℝ) (r : V → ℝ) : ℝ := radius N r * bell (fun _ => l) r

/-- The number of occupied slots at a site. -/
def count {τ : Type} (π : τ → V) (T : Finset τ) (y : V) : ℕ := (T.filter fun s => π s = y).card

theorem square_count {τ : Type} (π : τ → V) (T : Finset τ) (r : V → ℝ) :
    square π T r = ∏ y, |r y| ^ (2 * count π T y) := by
  rw [square, ← Finset.prod_fiberwise T π]
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [Finset.prod_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2], Finset.prod_const,
    pow_mul, sq_abs]
  rfl

/-- The integrals against the majorant factorize over the sites. -/
theorem moment_major {τ : Type} (π : τ → V) (T : Finset τ) (n : ℕ) (l : ℝ) (g : V → ℝ → ℝ) :
    moment (fun _ => 2 * n) π T (fun r => (∏ y, g y (r y)) * major N l r) =
      ∏ y, ∫ r : ℝ, g y r * (|r| ^ (2 * count π T y + ((N : ℕ) - 1)) *
        Real.exp (-(n - l / 2) * r ^ 2)) := by
  rw [← integral_fintype_prod_eq_prod, moment]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [major, radius, radial, square_count, bell, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [show -(n - l / 2) * r y ^ 2 = -(2 * (n : ℝ)) * r y ^ 2 / 2 + l * r y ^ 2 / 2 by ring,
    Real.exp_add, pow_add]
  ring

/-- The constant of the concentration. -/
def width (N : ℕ+) (l : ℝ) : ℝ := ((N : ℝ) + l) ^ 2 + 4 + 2 * N

theorem moment_square_le {τ : Type} (π : τ → V) {T : Finset τ} {n : ℕ} {l : ℝ} (hl : 0 ≤ l)
    (hn : 1 ≤ n) (hnl : l ≤ n) (hT : ∀ y, count π T y ≤ n) (x : V) :
    moment (fun _ => 2 * n) π T
        (fun r => (r x ^ 2 - (count π T x : ℝ) / n) ^ 2 * major N l r) ≤
      width N l / n * moment (fun _ => 2 * n) π T (major N l) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 < (n:ℝ) - l / 2 := by linarith
  let g (y : V) (r : ℝ) : ℝ := if y = x then (r ^ 2 - (count π T x : ℝ) / n) ^ 2 else 1
  have h1 : (fun r : V → ℝ => (r x ^ 2 - (count π T x : ℝ) / n) ^ 2 * major N l r) =
      fun r => (∏ y, g y (r y)) * major N l r := by
    funext r
    rw [Finset.prod_eq_single x (fun y _ hy => ite_eq_right hy) fun h => absurd (Finset.mem_univ x) h]
    simp
  have h2 : moment (fun _ => 2 * n) π T (major N l) = ∏ y, ∫ r : ℝ, (1:ℝ) *
      (|r| ^ (2 * count π T y + ((N : ℕ) - 1)) * Real.exp (-(n - l / 2) * r ^ 2)) := by
    rw [← moment_major π T n l fun _ _ => 1]
    simp
  rw [h1, h2, moment_major, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase (Finset.univ : Finset V) (fun y => ∫ r : ℝ, (1:ℝ) * _)
      (Finset.mem_univ x), ← mul_assoc]
  have h3 : ∏ y ∈ Finset.univ.erase x, ∫ r : ℝ, g y r *
        (|r| ^ (2 * count π T y + ((N : ℕ) - 1)) * Real.exp (-(n - l / 2) * r ^ 2)) =
      ∏ y ∈ Finset.univ.erase x, ∫ r : ℝ, 1 *
        (|r| ^ (2 * count π T y + ((N : ℕ) - 1)) * Real.exp (-(n - l / 2) * r ^ 2)) :=
    Finset.prod_congr rfl fun y hy => by
      simp only [g, Finset.ne_of_mem_erase hy, ite_false]
  rw [h3]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun y _ =>
    integral_nonneg fun r => by positivity)
  simp only [g, ite_true, one_mul]
  rw [gauss_square _ hb]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun r => by positivity)
  have hm : (count π T x : ℝ) ≤ n := by exact_mod_cast hT x
  have hm0 : (0:ℝ) ≤ count π T x := Nat.cast_nonneg _
  have hp : ((2 * count π T x + ((N : ℕ) - 1) : ℕ) : ℝ) + 1 = 2 * count π T x + N := by
    have := N.pos
    push_cast [Nat.cast_sub (show 1 ≤ (N : ℕ) from this)]
    ring
  rw [hp]
  generalize (count π T x : ℝ) = m at hm hm0
  have hN : (0:ℝ) < N := by exact_mod_cast N.pos
  have hb2 : (n:ℝ) ≤ 2 * (n - l / 2) := by linarith
  have e1 : (2 * m + N) / (2 * ((n:ℝ) - l / 2)) - m / n =
      (N + l * (m / n)) / (2 * (n - l / 2)) := by
    have hD : (0:ℝ) < 2 * (n - l / 2) := by positivity
    rw [div_sub_div _ _ hD.ne' hn0.ne', div_eq_div_iff (by positivity) hD.ne']
    have : m / n * n = m := div_mul_cancel₀ m hn0.ne'
    linear_combination -(2 * ((n:ℝ) - l / 2)) * l * this
  have hmn : m / n ≤ 1 := (div_le_one hn0).mpr hm
  have hmn0 : 0 ≤ m / n := by positivity
  have e2 : (N + l * (m / n)) / (2 * ((n:ℝ) - l / 2)) ≤ (N + l) / n :=
    div_le_div₀ (by positivity) (by nlinarith) hn0 hb2
  have e3 : ((N + l * (m / n)) / (2 * ((n:ℝ) - l / 2))) ^ 2 ≤ ((N:ℝ) + l) ^ 2 / n := by
    calc _ ≤ ((N + l) / n) ^ 2 := pow_le_pow_left₀ (by positivity) e2 2
      _ = (N + l) ^ 2 / (n * n) := by rw [div_pow, sq (n:ℝ)]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hn0 (le_mul_of_one_le_left hn0.le hn1)
  have e4 : (2 * m + N) / (2 * ((n:ℝ) - l / 2)) / (n - l / 2) ≤ (4 + 2 * N) / n := by
    rw [div_div]
    calc (2 * m + N) / (2 * ((n:ℝ) - l / 2) * (n - l / 2)) ≤ (2 * n + N) / (n * (n / 2)) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity)
            (mul_le_mul hb2 (by linarith) (by positivity) (by positivity))
      _ = (4 + 2 * (N / n)) / n := by field_simp; ring
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ hn0.le
          have : (N:ℝ) / n ≤ N := div_le_self hN.le hn1
          linarith
  rw [e1, width]
  calc _ ≤ ((N:ℝ) + l) ^ 2 / n + (4 + 2 * N) / n := add_le_add e3 e4
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot
