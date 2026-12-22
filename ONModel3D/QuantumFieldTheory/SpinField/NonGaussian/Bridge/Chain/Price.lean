module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marked

/-! Sum the first time marks over both ends of the physical window. The near-time tail uses the same unmodified graph as the ordinary exit bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

variable {P : List I → Prop} {Y : Finset I} {m t e : ℝ}

theorem probe_pair (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hc : ∀ x ∈ Y, q x = 1) (hm : 0 < m) (ht : 0 < t) (k : ℕ)
    (hp : ∀ u, P u → ∀ i ∈ u, q i = 1)
    (he : 0 ≤ e) (h : ENNReal.ofReal (response g 1 a b) ≤ kept g P a b + ENNReal.ofReal e) :
    (∑ y ∈ Y, pairResponse g 1 a b y / 2) / m ≤
      (∑ y ∈ Y, pairResponse g q a b y / 2) / m +
        (t*e + 1/t^k * see g 1 a b (fun r => (elapsed 1 Y r / m)^(k+1))) := by
  have hu (x : I) (_ : x ∈ Y) : (1:I → ℝ) x = 1 := rfl
  have hv : 0 ≤ see g 1 a b (fun r => (elapsed 1 Y r / m)^(k+1)) :=
    integral_nonneg_of_ae ((Marked.law_bound g a b zero_le_one).mono fun _ h =>
      pow_nonneg (div_nonneg (elapsed_nonneg h.2 Y) hm.le) _)
  have hq' : 0 ≤ (∑ y ∈ Y, pairResponse g q a b y / 2) / m :=
    div_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (pairResponse_nonneg g hq ..) zero_le_two) hm.le
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hq' (by positivity))).mp
  have hc' := tsum_le_tsum fun u => mark_exit g hq hQ a b hc m ht k hp u
  rw [tsum_add,tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,
    Marked.first g zero_le_one le_rfl a b hu hm,Marked.first g hq hQ a b hc hm] at hc'
  rw [ENNReal.ofReal_add hq' (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul ht.le,ENNReal.ofReal_mul (by positivity : 0 ≤ 1/t^k),
    time_cost g zero_le_one hm hu]
  refine hc'.trans (add_le_add le_rfl (add_le_add (mul_le_mul_right ?_ _) le_rfl))
  refine le_trans (le_of_eq ?_) (kept_gap g P h)
  exact tsum_congr fun u => by by_cases hu : P u <;> simp [hu]

theorem probe_price (hq : 0 ≤ q) (hQ : q ≤ 1) (D : Finset I)
    (hc : ∀ x ∈ Y, q x = 1) (hm : 0 < m) (ht : 0 < t) (k : ℕ)
    (hp : ∀ u, P u → ∀ i ∈ u, q i = 1) (he : 0 ≤ e)
    (h : ∀ a ∈ D, ∀ b ∈ D, ENNReal.ofReal (response g 1 a b) ≤ kept g P a b + ENNReal.ofReal e) :
    (probe g 1 D Y - probe g q D Y) / m ≤
      t * ((D.card:ℝ)^2 * e) + 1/t^k * timeMoment g 1 D Y m (k+1) := by
  have hh := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
    probe_pair g hq hQ hc hm ht k hp he (h a ha b hb)
  simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at hh
  rw [sub_div,sub_le_iff_le_add',probe,probe,timeMoment,innerSum]
  unfold Trial.markMass outer
  simp only [sq,mul_assoc,← Finset.sum_div] at hh ⊢
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
