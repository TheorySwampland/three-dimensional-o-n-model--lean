module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Size
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! The data of one report and the orders in its size. The formal part of positive/change.md (3), positive/companion.md (3)
and positive/single.md (5), for one or two sides at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset Table.Partition Table.Partition.Series Asymptotics Filter

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The property passes to the subsets. -/
def Hereditary (p : Finset J → Prop) : Prop := ∀ A B, A ⊆ B → p B → p A

omit [Fintype J] in
/-- The low part of a square only uses the low part. -/
theorem cut_square {p : Finset J → Prop} [DecidablePred p] (hp : Hereditary p) (b : Series J ℝ) :
    cut p (b * b) = cut p (cut p b * cut p b) := by
  ext B
  simp only [cut]
  split_ifs with h
  · refine Series.mul_congr (fun S hS => ?_) fun S hS => ?_ <;>
      exact (ite_eq_left (hp S B hS h)).symm
  · rfl

/-- The data of one report: the coefficient `b` of the logarithm of the generating function, the
table `Γ`, the coefficient `h` of the uncorrected table, the noise `ε` and the mean `ρ` of the
report, the size `e` of the report and the size `s` of the table. -/
structure Move (J : Type) [Fintype J] [DecidableEq J] where
  b : Series J ℝ
  Γ : Series J ℝ
  h : Series J ℝ
  ε : ℝ
  ρ : ℝ
  e : ℝ
  s : ℝ
  e_nonneg : 0 ≤ e
  e_le : e ≤ 1/4
  s_nonneg : 0 ≤ s
  mean : |ρ| ≤ e
  noise : |ε| ≤ 2
  square : ε^2 = 1 - ρ^2 - 2*ρ*ε
  start : b ∅ = 0
  size_b : ell b ≤ e
  size_table : ell Γ ≤ s
  size_h : ell h ≤ e * s

namespace Move

variable (p : Finset J → Prop) [DecidablePred p] (d : Move J)

/-- The factor in front of the noise in the exact step. -/
def θ : ℝ := d.ε / (1 - d.ρ^2)

/-- The coefficient of the correction. -/
def R : Series J ℝ := cut p d.b

/-- The coefficient of the noise in the corrected table. -/
def H : Series J ℝ := d.h - d.R p * d.Γ

/-- The drift. -/
def X : Series J ℝ := d.R p * d.H p +
  const (1/2) * ((d.R p * d.R p - cut p (d.R p * d.R p)) * d.Γ)

/-- The table after the report. -/
def next : Series J ℝ :=
  expo (-cut p (loga (const d.θ * d.b))) * (d.Γ + const d.θ * d.h)

end Move

section Order

attribute [local instance] seriesRing

theorem norm_eq_ell (F : Series J ℝ) : ‖F‖ = ell F := rfl

omit [Fintype J] [DecidableEq J] in
theorem cut_add (p : Finset J → Prop) [DecidablePred p] (F G : Series J ℝ) :
    cut p (F + G) = cut p F + cut p G := by
  ext B
  simp only [cut, Series.add_apply]
  split_ifs <;> simp

omit [Fintype J] [DecidableEq J] in
theorem cut_neg (p : Finset J → Prop) [DecidablePred p] (F : Series J ℝ) :
    cut p (-F) = -cut p F := by
  ext B
  simp only [cut, Series.neg_apply]
  split_ifs <;> simp

omit [Fintype J] in
theorem cut_const_mul (p : Finset J → Prop) [DecidablePred p] (c : ℝ) (F : Series J ℝ) :
    cut p (const c * F) = const c * cut p F := by
  ext B
  rw [const_mul_apply]
  simp only [cut]
  split_ifs
  · exact const_mul_apply c F B
  · rw [mul_zero]

/-- A family of tables is of the order `k` in the size of the report. -/
def Order (k : ℕ) (F : Move J → Series J ℝ) : Prop := F =O[⊤] fun d => d.e ^ k

variable {k l : ℕ} {F G : Move J → Series J ℝ}

theorem order_iff : Order k F ↔ ∃ C, ∀ d, ell (F d) ≤ C * d.e ^ k := by
  rw [Order, isBigO_top]
  refine exists_congr fun C => forall_congr' fun d => ?_
  rw [Real.norm_of_nonneg (pow_nonneg d.e_nonneg k)]
  rfl

theorem Order.congr (hF : Order k F) (h : ∀ d, F d = G d) : Order k G := by
  rwa [show G = F from funext fun d => (h d).symm]

theorem Order.mul (hF : Order k F) (hG : Order l G) : Order (k+l) fun d => F d * G d := by
  have h := IsBigO.mul hF hG
  simp only [← pow_add] at h
  exact h

theorem Order.add (hF : Order k F) (hG : Order k G) : Order k fun d => F d + G d :=
  IsBigO.add hF hG

theorem Order.neg (hF : Order k F) : Order k fun d => -F d := IsBigO.neg_left hF

theorem Order.sub (hF : Order k F) (hG : Order k G) : Order k fun d => F d - G d := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

theorem Order.mono (hkl : k ≤ l) (hF : Order l F) : Order k F := by
  obtain ⟨C,h⟩ := order_iff.mp hF
  refine order_iff.mpr ⟨|C|, fun d => (h d).trans ?_⟩
  exact mul_le_mul (le_abs_self C) (pow_le_pow_of_le_one d.e_nonneg
    (d.e_le.trans (by norm_num)) hkl) (pow_nonneg d.e_nonneg l) (abs_nonneg C)

theorem Order.cut (p : Finset J → Prop) [DecidablePred p] (hF : Order k F) :
    Order k fun d => cut p (F d) := by
  obtain ⟨C,h⟩ := order_iff.mp hF
  exact order_iff.mpr ⟨C, fun d => (ell_cut_le p _).trans (h d)⟩

theorem order_const {c : Move J → ℝ} {C : ℝ} (h : ∀ d, |c d| ≤ C * d.e ^ k) :
    Order k fun d => const (c d) := order_iff.mpr ⟨C, fun d => by rw [ell_const]; exact h d⟩

/-- The expansion of a sum over partitions for a small family. -/
theorem order_parted (c : ℕ → ℝ) {m : Move J → Series J ℝ} (h0 : ∀ d, m d ∅ = 0)
    (hm : Order 1 m) : Order 3 fun d => parted c (m d) -
      (const (c 0) + const (c 1) * m d + const (c 2 / 2) * (m d * m d)) := by
  obtain ⟨C,h⟩ := order_iff.mp hm
  simp only [pow_one] at h
  have h1 (d : Move J) : ell (m d) ≤ |C| + 1 := by
    refine (h d).trans ?_
    have h2 := mul_le_mul (le_abs_self C) (d.e_le.trans (by norm_num : (1/4:ℝ) ≤ 1)) d.e_nonneg
      (abs_nonneg C)
    linarith
  refine order_iff.mpr ⟨partedBound c J * ((|C|+1) ^ Fintype.card J * |C| ^ 3), fun d => ?_⟩
  refine (parted_expand c (h0 d) (by linarith [abs_nonneg C]) (h1 d)).trans ?_
  rw [mul_assoc, mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ell_nonneg _)
    ((h d).trans (mul_le_mul_of_nonneg_right (le_abs_self C) d.e_nonneg)) 3) (by positivity))
    (partedBound_nonneg c)

theorem Move.den_pos (d : Move J) : 15/16 ≤ 1 - d.ρ^2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg d.ρ) (d.mean.trans d.e_le) 2
  rw [sq_abs] at h1
  linarith

theorem Move.theta_le (d : Move J) : |d.θ| ≤ 3 := by
  have h1 := d.den_pos
  rw [Move.θ, abs_div, abs_of_pos (by linarith : 0 < 1 - d.ρ^2), div_le_iff₀ (by linarith)]
  linarith [d.noise]

theorem order_theta : Order 0 fun d : Move J => const d.θ :=
  order_const (C := 3) fun d => by rw [pow_zero, mul_one]; exact d.theta_le

theorem order_theta_sub : Order 2 fun d : Move J => const (d.θ - d.ε) :=
  order_const (C := 3) fun d => by
    have h1 := d.den_pos
    have h2 : d.θ - d.ε = d.θ * d.ρ^2 := by
      rw [Move.θ]; field_simp; ring
    rw [h2, abs_mul, abs_pow]
    exact mul_le_mul d.theta_le (pow_le_pow_left₀ (abs_nonneg _) d.mean 2) (by positivity)
      (by norm_num)

theorem order_theta_sq : Order 1 fun d : Move J => const (d.θ^2 - 1) :=
  order_const (C := 100) fun d => by
    have h1 := d.den_pos
    have h2 : d.θ^2 - 1 = (d.θ - d.ε) * (d.θ + d.ε) - d.ρ * (d.ρ + 2*d.ε) := by
      have := d.square; linear_combination this
    have h3 : d.θ - d.ε = d.θ * d.ρ^2 := by
      rw [Move.θ]; field_simp; ring
    have h4 := d.mean
    have h5 := d.theta_le
    have h6 := d.noise
    have h7 := d.e_nonneg
    have h8 := d.e_le
    have h9 : |d.θ + d.ε| ≤ 5 := (abs_add_le _ _).trans (by linarith)
    have h10 : |d.ρ + 2*d.ε| ≤ 5 := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_two]; linarith)
    have h11 : |d.ρ|^2 ≤ d.e := by nlinarith [abs_nonneg d.ρ]
    rw [h2, h3, pow_one]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_pow]
    have h12 : |d.θ| * |d.ρ|^2 * |d.θ + d.ε| ≤ 3 * d.e * 5 := by gcongr
    have h13 : |d.ρ| * |d.ρ + 2*d.ε| ≤ d.e * 5 := by gcongr
    linarith

theorem order_b : Order 1 fun d : Move J => d.b := order_iff.mpr ⟨1, fun d => by
  rw [pow_one, one_mul]; exact d.size_b⟩

end Order

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
