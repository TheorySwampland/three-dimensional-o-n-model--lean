module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Alignment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A small dilation for the coefficientwise normalization and the
four replacements at adjacent depths. The density is changed just
once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine

open Finset PowerSeries Real

variable {k : ℕ} {r K δ c J : ℝ}

/-- A bound on the true constant and the positive coefficient sum
puts the formal reference on the required branch. -/
theorem near_one {v : Direction} (hr : 0 ≤ r) (hu : r ≤ 1)
    (hz : |1 - coeff 0 v| ≤ 1/16)
    (hp : ∑ i ∈ range k, |coeff (i+1) v| ≤ K) (hk : r*K ≤ 1/16) :
    testNorm k r (1-v) ≤ 1/8 := by
  rw [testNorm, radius_eq, sum_range_succ', abs_of_nonneg hr]
  simp only [realNorm_eq, map_sub, coeff_one, Nat.succ_ne_zero, ↓reduceIte,
    zero_sub, abs_neg, pow_zero, mul_one]
  have hs : ∑ i ∈ range k, |coeff (i+1) v| * r^(i+1) ≤ r * K := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp hr)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm r, pow_succ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hr (pow_le_one₀ hr hu)) (abs_nonneg _)
  linarith only [hs, hk, hz]

/-- The price of removing the dilation is of fixed order, independent
of how many other legs will be read. -/
theorem calibration_cost {ε : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hd : 0 ≤ δ)
    (hj : 0 ≤ J) (hε : (k+2:ℝ)*ε ≤ c) (hc : 192 ≤ exp (c*J))
    (hv : r⁻¹ ≤ exp (ε*J)) (hk : K ≤ exp (ε*J)) (hδ : δ ≤ exp (-4*c*J)) :
    192 * (r⁻¹)^k * K^2 * δ ≤ exp (-2*c*J) := by
  have h₁ := mul_le_mul hc (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hv k)
    (by positivity) (exp_pos _).le
  have h₂ := mul_le_mul h₁ (pow_le_pow_left₀ hK hk 2) (sq_nonneg _) (by positivity)
  refine (mul_le_mul h₂ hδ hd (by positivity)).trans ?_
  rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hε hj]

variable {Ω I : Type} [DecidableEq I] {s : Finset Ω} {u : Finset I} {W B : ℝ}
    {q A : Ω → ℝ} {f g : Ω → I → Direction} {ρ σ : Ω → Direction}

/-- An exterior error at one ring is tested against the conditional
mean of that error on the common exterior. The other legs can already
be on either depth. -/
theorem adjacent_of_projection {Y : Type} (key : I → Ω → Y)
    (hd : 0 ≤ δ) (hm : ∀ T ⊆ u, Control s q k u (mix T f g) A B W)
    (he : ∑ x ∈ s, q x * testNorm k 1 (ρ x - σ x)^4 ≤ δ^4)
    (ho : ∀ i ∈ u, ∀ x ∈ s, ∀ y ∈ s, key i x = key i y →
      ∀ j ∈ u.erase i, f x j = f y j ∧ g x j = g y j)
    (hp : ∀ i ∈ u, ∑ x ∈ s,
      q x * testNorm k 1 (project s q (key i) (fun y => ρ y * (f y i - g y i)) x)^4 ≤ δ^4) :
    Adjacent s q k u ρ σ f g A B W δ := by
  refine ⟨hd, hm, he, fun T ht i hi _ =>
    ⟨Y, key i, _, exterior_project (hm T ht).nonneg ?_, hp i hi⟩⟩
  intro x hx y hy he j hj
  obtain ⟨hf, hg⟩ := ho i hi x hx y hy he j hj
  simp only [mix, hf, hg]

/-- Once both predictions are on the same ring their difference can
be used directly, for example by the calibrated two-copy estimate. -/
theorem adjacent_of_calibration (hd : 0 ≤ δ)
    (hm : ∀ T ⊆ u, Control s q k u (mix T f g) A B W)
    (hp : ∀ i ∈ u,
      ∑ x ∈ s, q x * testNorm k 1 (ρ x * (f x i - g x i))^4 ≤ δ^4) :
    Adjacent s q k u ρ ρ f g A B W δ := by
  refine ⟨hd, hm, ?_, fun _ _ i hi _ => direct (hp i hi)⟩
  simpa using (show (0:ℝ) ≤ δ^4 from by positivity)

/-- Change starting layer, move to a common exterior ring, calibrate
there, then return to the other prescribed ring. All costs are in
coefficient order k and on a single joint experiment. -/
theorem compare_depths {h i j : Ω → I → Direction}
    (h₁ : Adjacent s q k u ρ σ f h A B W δ)
    (h₂ : Adjacent s q k u σ σ h i A B W δ)
    (h₃ : Adjacent s q k u σ σ i j A B W δ)
    (h₄ : Adjacent s q k u σ σ j g A B W δ)
    (hδ : δ ≤ exp (-2*c*J)) (hw : W ≤ exp (c*J)) :
    |value s q k ρ u f - value s q k σ u g| ≤ 4 * (4*B)^u.card * exp (-c*J) := by
  refine (abs_sub_le _ (value s q k σ u h) _).trans ?_
  have he := (abs_sub_le (value s q k σ u h) (value s q k σ u i) _).trans
    (add_le_add (h₂.exponential hδ hw)
      ((abs_sub_le _ (value s q k σ u j) _).trans
        (add_le_add (h₃.exponential hδ hw) (h₄.exponential hδ hw))))
  exact (add_le_add (h₁.exponential hδ hw) he).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine
