module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Price
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Margin

/-! The inner fourth-order estimate pays for the variance loss even along an arbitrarily weak outer leg. The bound uses the unmodified cell variance without a ratio on a weak edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

open Projection
variable {P : List I → Prop} {D Y : Finset I} {m t e R : ℝ} {n k : ℕ}

structure Protected (q : I → ℝ) (D : Finset I) (P : List I → Prop) (e : ℝ) (n : ℕ) : Prop where
  nonneg : 0 ≤ q
  upper : q ≤ 1
  clean : ∀ i ∈ D, q i = 1
  confined : ∀ u, P u → ∀ i ∈ u, q i = 1
  cost : 0 ≤ e
  exit : ∀ a ∈ D, ∀ b ∈ D,
    ENNReal.ofReal (response g 1 a b) ≤ Chain.kept g P a b + ENNReal.ofReal e
  samples : 2 ≤ n
  mass : 0 < mag g 1 D
  small : (n:ℝ)^2 * shortage g (flat D) 1 ≤ mag g 1 D ^ 2
  loss : 4*(n:ℝ)*((D.card:ℝ)^2 * e) ≤ mag g 1 D

variable {g}

theorem Protected.price (h : Protected g q D P e n) :
    (n:ℝ) * ((D.card:ℝ)^2 * e) ≤ mag g 1 D := by
  have he := h.cost
  linarith only [h.loss,show 0 ≤ (n:ℝ) * ((D.card:ℝ)^2 * e) by positivity]

theorem Protected.kept (h : Protected g q D P e n) :
    ∀ a b, flat D a ≠ 0 → flat D b ≠ 0 →
      ENNReal.ofReal (response g 1 a b) ≤ Chain.kept g P a b + ENNReal.ofReal e :=
  fun a b ha hb => h.exit a (by by_contra hn; exact ha (ite_eq_right hn))
    b (by by_contra hn; exact hb (ite_eq_right hn))

theorem Protected.margin (h : Protected g q D P e n) :
    (n:ℝ) * Real.sqrt (shortage g (flat D) q) ≤ 12 * mag g 1 D := by
  rw [← variance_flat]
  refine Projection.margin g (flat_nonneg D) h.nonneg h.upper h.confined h.kept h.cost h.samples
    (by rw [variance_flat]; exact h.mass) (by rw [variance_flat]; exact h.small) ?_
  rw [flat_weight,variance_flat]
  exact h.loss

theorem Protected.deterministic (h : Protected g q D P e n) :
    (n:ℝ) * (mag g 1 D - mag g q D) ≤ mag g 1 D := by
  have ht := family_loss g (flat_nonneg D) h.nonneg h.upper h.confined h.kept h.cost 0
  rw [family_first,family_first,flat_weight] at ht
  simp only [Nat.cast_zero,zero_add,pow_zero,one_mul] at ht
  exact (mul_le_mul_of_nonneg_left (by linarith only [ht] :
    mag g 1 D - mag g q D ≤ (D.card:ℝ)^2 * e) (Nat.cast_nonneg n)).trans h.price

theorem Protected.ordinary (h : Protected g q D P e n) (a : I) :
    (n:ℝ) * outer g q a D (fun r => mag g q D - mag g r D) ≤ 24 * mag g 1 D * row g q a D := by
  refine (mul_le_mul_of_nonneg_left (weak_flat g h.nonneg a D) (Nat.cast_nonneg n)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h.margin (row_nonneg g q a D)]

theorem tail_ratio (ht : 0 < t) (hk : (n:ℝ) ≤ t^(k+1)) :
    (n:ℝ) * (1/t^k) ≤ t := by
  rwa [one_div,← div_eq_mul_inv,div_le_iff₀ (by positivity),← pow_succ']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
