module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Auxiliary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Change

/-! Approximating the matching polynomial with distinct auxiliary vertices, after taking
the lattice limit at each fixed number of vertices, nullcone/diagram.md (7). The error
is uniform in the auxiliary positions as long as all the incident weights approximate
the prescribed weights within `1 / d`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset

variable {ι : Type} [LinearOrder ι] {V S A : Finset ι} {u : ι}
  {W : ι → ι → ℝ} {H : ι → ℝ} {r K B z : ℝ} {d : ℕ}

/-- The factor for one deletion. It need only be uniform in the number `d` of auxiliary
sites, for fixed number of original sites and bounded interpolation interval. -/
def price (m : ℕ) (B : ℝ) : ℝ := (B + 2 + m * B) + m

theorem le_price (m : ℕ) (hB : 1 ≤ B) : B ≤ price m B := by
  have : 0 ≤ (m : ℝ) * B := by positivity
  unfold price
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem product_difference {X Y a b P : ℝ} (hd : 1 ≤ (d : ℝ)) (hB : 1 ≤ B)
    (hb : |b| ≤ B) (ha : |a - b| ≤ 1 / d) (hy : |Y| ≤ P)
    (hx : |X - Y| ≤ P / d) : |a * X - b * Y| ≤ (B + 2) * P / d := by
  have hp := (abs_nonneg _).trans hy
  have hd' : (0 : ℝ) < d := by linarith
  have ha' : |a| ≤ B + 1 := by
    have h1 := (abs_sub_abs_le_abs_sub a b).trans ha
    have h2 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_iff₀ hd']; linarith
    linarith
  rw [show a * X - b * Y = a * (X - Y) + (a - b) * Y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul ha' hx (abs_nonneg _) (by positivity))
    (mul_le_mul ha hy (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

omit [LinearOrder ι] in
theorem auxiliary_average {P b Y : ℝ} {m : ℕ} {X a : ι → ℝ} (hd : 1 ≤ (d : ℝ)) (hB : 1 ≤ B)
    (hs : A.card ≤ d) (hl : d ≤ A.card + m) (hb : |b| ≤ B) (hy : |Y| ≤ P)
    (ha : ∀ v ∈ A, |a v - b| ≤ 1 / d) (hx : ∀ v ∈ A, |X v - Y| ≤ P / d) :
    |(∑ v ∈ A, a v / d * X v) - b * Y| ≤ (B + 2 + m * B) * P / d := by
  have hp := (abs_nonneg _).trans hy
  have hd' : (0 : ℝ) < d := by linarith
  have hs' : (A.card : ℝ) ≤ d := by exact_mod_cast hs
  have hl' : (d : ℝ) - A.card ≤ m := by
    rw [sub_le_iff_le_add', add_comm]
    exact_mod_cast (by omega : d ≤ m + A.card)
  have h1 : |∑ v ∈ A, (a v * X v - b * Y)| ≤ (B + 2) * P := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun v hv =>
      product_difference hd hB hb (ha v hv) hy (hx v hv)).trans ?_)
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hs' (by positivity)).trans_eq (mul_div_cancel₀ _ hd'.ne')
  have h2 : |((d : ℝ) - A.card) * (b * Y)| ≤ m * B * P := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs'), mul_assoc]
    exact mul_le_mul hl' (mul_le_mul hb hy (abs_nonneg _) (by positivity)) (by positivity)
      (Nat.cast_nonneg _)
  have he : (∑ v ∈ A, a v / d * X v) - b * Y =
      ((∑ v ∈ A, (a v * X v - b * Y)) - ((d : ℝ) - A.card) * (b * Y)) / d := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    simp only [div_mul_eq_mul_div, ← sum_div]
    field_simp
    ring
  rw [he, abs_div, Nat.abs_cast, add_mul]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h1 h2)) hd'.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
