module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Step

/-! Sum the corner inequality over the marks of one window. All terms become joint readings of at most three clocks, apart from the deficits. The mean of the deficits is read with at most two clocks between two short legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory
open Bridge Threshold State Long.Cone.Flow
open Height.Wave (Space)
variable {S : Arrival} {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ} {l M f : ℝ}
  {ω κ ζ φ : Space → ℝ} {r : ↥S.box → ℝ} {a b : ↥S.box}

/-- A joint reading of clocks at a terminal window, before division by the row. -/
def gather (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (L : List (Space → ℝ)) (f : Space → ℝ) : ℝ :=
  ∑ b, f (place v S.o b.val) * mean S.graph S.q S.a b (clocks S ν v L)

theorem reading_eq (L : List (Space → ℝ)) (f : Space → ℝ) :
    reading S ν v L f = gather S ν v L f / S.row v := rfl

@[fun_prop] theorem continuous_clocks (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (v : ℕ) (L : List (Space → ℝ)) : Continuous (clocks S ν v L) := by
  induction L with
  | nil => exact continuous_const
  | cons φ L ih =>
    rw [show clocks S ν v (φ :: L) = fun r => tick S ν v φ r * clocks S ν v L r from
      funext fun r => clocks_cons S ν v L]
    exact (continuous_tick S ν v).mul ih

theorem clocks_one (φ : Space → ℝ) (r : ↥S.box → ℝ) : clocks S ν v [φ] r = tick S ν v φ r := by
  rw [clocks_cons,clocks_nil,mul_one]

namespace Local

theorem mean_combine (h : Local S ν v l ζ) {f₀ f₁ f₂ f₃ : (↥S.box → ℝ) → ℝ} (h₀ : Continuous f₀)
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (c₀ c₁ c₂ c₃ : ℝ) (a b : ↥S.box) :
    mean S.graph S.q a b (fun r => c₀*f₀ r + c₁*f₁ r + c₂*f₂ r + c₃*f₃ r) =
      c₀*mean S.graph S.q a b f₀ + c₁*mean S.graph S.q a b f₁ + c₂*mean S.graph S.q a b f₂ +
        c₃*mean S.graph S.q a b f₃ := by
  have i₀ := (h.integrable h₀ a b).const_mul c₀
  have i₁ := (h.integrable h₁ a b).const_mul c₁
  have i₂ := (h.integrable h₂ a b).const_mul c₂
  have i₃ := (h.integrable h₃ a b).const_mul c₃
  have e₁ := integral_add i₀ i₁
  have e₂ := integral_add (i₀.add i₁) i₂
  have e₃ := integral_add ((i₀.add i₁).add i₂) i₃
  simp only [integral_const_mul,Pi.add_apply] at e₁ e₂ e₃
  unfold mean
  rw [e₃,e₂,e₁]

theorem mean_cubic (h : Local S ν v l ζ) (a b : ↥S.box) :
    mean S.graph S.q a b (clocks S ν v []) - (2+2*l)*mean S.graph S.q a b (clocks S ν v [ζ]) +
      (1+4*l)*mean S.graph S.q a b (clocks S ν v [ζ,ζ]) -
        2*l*mean S.graph S.q a b (clocks S ν v [ζ,ζ,ζ]) ≤
      mean S.graph S.q a b (weight S ν v l ζ) := by
  have hc (L : List (Space → ℝ)) : Continuous (clocks S ν v L) := continuous_clocks S ν v L
  have he := h.mean_combine (hc []) (hc [ζ]) (hc [ζ,ζ]) (hc [ζ,ζ,ζ]) 1 (-(2+2*l)) (1+4*l) (-(2*l)) a b
  refine le_trans (le_of_eq ?_) (he.symm.trans_le (h.mean_mono (by fun_prop) (by fun_prop)
    (fun r h₀ h₁ => ?_) a b))
  · ring
  refine le_trans (le_of_eq ?_) (h.bounds h₀ h₁).2.2.2.1
  simp only [clocks_cons,clocks_nil]
  ring

theorem mean_marked (h : Local S ν v l ζ) (hω : ∀ x, 0 ≤ ω x) (a b : ↥S.box) :
    ∑ x, ω (place v S.o x.val) * mean S.graph S.q a b
        (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x) ≤
      unit ν v * ((Real.exp (-(l/2))+4)*mean S.graph S.q a b (clocks S ν v [ω]) -
        8*mean S.graph S.q a b (clocks S ν v [ω,ζ]) + 4*mean S.graph S.q a b (clocks S ν v [ω,ζ,ζ])) := by
  have hc (L : List (Space → ℝ)) : Continuous (clocks S ν v L) := continuous_clocks S ν v L
  have hm (x : ↥S.box) : Integrable (fun t : History ↥S.box => ω (place v S.o x.val) *
      marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x (t 0)) (Marked.law S.graph S.q a b) :=
    h.integrable (f := fun r => ω (place v S.o x.val) * marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x r)
      (by unfold marked; fun_prop) a b
  have he := h.mean_combine (hc [ω]) (hc [ω,ζ]) (hc [ω,ζ,ζ]) (hc []) (unit ν v*(Real.exp (-(l/2))+4))
    (-(unit ν v*8)) (unit ν v*4) 0 a b
  have hs : ∑ x, ω (place v S.o x.val) * mean S.graph S.q a b
      (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x) = mean S.graph S.q a b fun r =>
        ∑ x, ω (place v S.o x.val) * marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x r := by
    unfold mean
    simp only [← integral_const_mul]
    exact (integral_finsetSum _ fun x _ => hm x).symm
  rw [hs]
  refine (h.mean_mono (by unfold marked; fun_prop) (by fun_prop) (fun r h₀ h₁ => ?_) a b).trans
    (he.trans_le (le_of_eq (by ring)))
  have hu := unit_pos ν v h.free
  have hw : ∑ x, ω (place v S.o x.val) * marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x r =
      unit ν v * (tick S ν v ω r * weight S ν v l ζ r) := by
    rw [← mul_assoc,tick,mul_div_cancel₀ _ hu.ne',Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => (mul_assoc ..).symm
  rw [hw]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.bounds h₀ h₁).2.2.2.2
    (tick_nonneg S ν v h.free hω h₁)) hu.le).trans_eq ?_
  simp only [clocks_cons,clocks_nil]
  ring

theorem step (h : Local S ν v l ζ) (hκ : ∀ x, 0 ≤ κ x) (hω : ∀ x, 0 ≤ ω x) (hf₀ : 0 ≤ f) (hM₀ : 0 ≤ M)
    (hM : ∀ x : ↥S.box, ω (place v S.o x.val) ≠ 0 → ∑ b, ∑ c, κ (place v S.o b.val) *
      κ (place v S.o c.val) * pairResponse S.graph S.q b c x ≤ M)
    (hf : ∀ x : ↥S.box, ω (place v S.o x.val) ≠ 0 →
      ∑ b, κ (place v S.o b.val) * response S.graph S.q b x ≤ f) :
    M * (gather S ν v [] ω - (2+2*l)*gather S ν v [ζ] ω + (1+4*l)*gather S ν v [ζ,ζ] ω -
        2*l*gather S ν v [ζ,ζ,ζ] ω) ≤
      4*f*unit ν v * ((Real.exp (-(l/2))+4)*gather S ν v [ω] κ - 8*gather S ν v [ω,ζ] κ +
        4*gather S ν v [ω,ζ,ζ] κ) +
      ∑ x, ω (place v S.o x.val) * deficit S ν v l M κ ζ x * response S.graph S.q S.a x := by
  let R (b x : ↥S.box) := mean S.graph S.q S.a b (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x)
  have hR (b x : ↥S.box) : 0 ≤ R b x := mean_nonneg _ h.low (fun r h₀ h₁ =>
    mul_nonneg (sub_nonneg.mpr (h₁ x)) (h.bounds h₀ h₁).1) S.a b
  have hx (x : ↥S.box) : ω (place v S.o x.val) * (M * mean S.graph S.q S.a x (weight S ν v l ζ)) ≤
      4*f * (ω (place v S.o x.val) * ∑ b, κ (place v S.o b.val) * R b x) +
        ω (place v S.o x.val) * deficit S ν v l M κ ζ x * response S.graph S.q S.a x := by
    by_cases h0 : ω (place v S.o x.val) = 0
    · simp only [h0,zero_mul,mul_zero,add_zero,le_refl]
    have hc := corner S.graph h.chance_nonneg h.chance_sum h.low h.high (rounds S ν v l ζ)
      (κ := fun b => κ (place v S.o b.val)) (fun b => hκ _) S.a x (hM x h0)
    have hs : 0 ≤ ∑ b, κ (place v S.o b.val) * R b x :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hκ _) (hR b x)
    have hb := mul_le_mul_of_nonneg_right (hf x h0) hs
    have ht := mul_le_mul_of_nonneg_left hc (hω (place v S.o x.val))
    have hb' := mul_le_mul_of_nonneg_left hb (hω (place v S.o x.val))
    change _ * (M * mean S.graph S.q S.a x (weight S ν v l ζ)) ≤ _ * (4*_*(∑ b, κ (place v S.o b.val) * R b x) +
      response S.graph S.q S.a x * deficit S ν v l M κ ζ x) at ht
    linarith only [ht,hb']
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hx x
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  refine le_trans ?_ (hsum.trans (add_le_add_left (?_ : _ ≤ _) _))
  · simp only [gather,Finset.mul_sum]
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.mean_cubic S.a x) hM₀)
      (hω (place v S.o x.val))
    refine le_trans (le_of_eq ?_) this
    ring
  · rw [mul_assoc (4*f)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have he : ∑ x, ω (place v S.o x.val) * ∑ b, κ (place v S.o b.val) * R b x =
        ∑ b, κ (place v S.o b.val) * ∑ x, ω (place v S.o x.val) * R b x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    rw [he]
    refine (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h.mean_marked hω S.a b) (hκ _)).trans_eq ?_
    simp only [gather,Finset.mul_sum]
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
