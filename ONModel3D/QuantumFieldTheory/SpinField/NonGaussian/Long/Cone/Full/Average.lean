module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Definition

/-! The mean deficit of the marked short pairs in one window. The loops cost at most the clock of one more mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory
open Bridge Threshold State Long.Cone.Flow
open Height.Wave (Space)
variable {S : Arrival} {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ} {l M : ℝ}
  {ω κ ζ : Space → ℝ}

namespace Local

theorem mean_lower (h : Local S ν v l ζ) (hω : ∀ x, 0 ≤ ω x) (a b : ↥S.box) :
    unit ν v * (mean S.graph S.q a b (clocks S ν v [ω]) -
        2*l*mean S.graph S.q a b (clocks S ν v [ω,ζ])) ≤
      ∑ x, ω (place v S.o x.val) * mean S.graph S.q a b
        (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x) := by
  have hc (L : List (Space → ℝ)) : Continuous (clocks S ν v L) := continuous_clocks S ν v L
  have hm (x : ↥S.box) : Integrable (fun t : History ↥S.box => ω (place v S.o x.val) *
      marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x (t 0)) (Marked.law S.graph S.q a b) :=
    h.integrable (f := fun r => ω (place v S.o x.val) * marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x r)
      (by unfold marked; fun_prop) a b
  have he := h.mean_combine (hc [ω]) (hc [ω,ζ]) (hc []) (hc []) (unit ν v) (-(unit ν v*(2*l))) 0 0 a b
  have hs : ∑ x, ω (place v S.o x.val) * mean S.graph S.q a b
      (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x) = mean S.graph S.q a b fun r =>
        ∑ x, ω (place v S.o x.val) * marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x r := by
    unfold mean
    simp only [← integral_const_mul]
    exact (integral_finsetSum _ fun x _ => hm x).symm
  rw [hs]
  refine (le_of_eq (by ring)).trans (he.symm.trans_le
    (h.mean_mono (by fun_prop) (by unfold marked; fun_prop) (fun r h₀ h₁ => ?_) a b))
  have hu := unit_pos ν v h.free
  have hw : ∑ x, ω (place v S.o x.val) * marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x r =
      unit ν v * (tick S ν v ω r * weight S ν v l ζ r) := by
    rw [← mul_assoc,tick,mul_div_cancel₀ _ hu.ne',Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => (mul_assoc ..).symm
  rw [hw]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.bounds h₀ h₁).2.2.1 (tick_nonneg S ν v h.free hω h₁)) hu.le)
  simp only [clocks_cons,clocks_nil]
  ring

theorem average (h : Local S ν v l ζ) (hκ : ∀ x, 0 ≤ κ x) (hω : ∀ x, 0 ≤ ω x) (M : ℝ) :
    ∑ x : ↥S.box, ω (place v S.o x.val) * deficit S ν v l M κ ζ x ≤
      M * (∑ x : ↥S.box, ω (place v S.o x.val)) -
        2 * unit ν v * (between S ν v [ω] κ κ - 2*l*between S ν v [ω,ζ] κ κ) := by
  let R (b c x : ↥S.box) := mean S.graph S.q b c (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x)
  let K (b c : ↥S.box) := κ (place v S.o b.val) * κ (place v S.o c.val)
  have hK (b c : ↥S.box) : 0 ≤ K b c := mul_nonneg (hκ _) (hκ _)
  have he : ∑ x : ↥S.box, ω (place v S.o x.val) * deficit S ν v l M κ ζ x =
      M * (∑ x : ↥S.box, ω (place v S.o x.val)) -
        2 * ∑ b, ∑ c, K b c * ∑ x, ω (place v S.o x.val) * R b c x := by
    have hs : ∑ b, ∑ c, K b c * ∑ x, ω (place v S.o x.val) * R b c x =
        ∑ x : ↥S.box, ω (place v S.o x.val) * ∑ b, ∑ c, K b c * R b c x := by
      simp only [Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => mul_left_comm ..
    rw [hs,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      change _ * (M - 2 * ∑ b, ∑ c, K b c * R b c x) = _
      ring
  rw [he]
  refine sub_le_sub_left ?_ _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (h.mean_lower hω b c) (hK b c))
  simp only [between,Finset.mul_sum]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
