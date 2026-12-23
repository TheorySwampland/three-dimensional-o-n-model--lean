module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Power

/-! The corner inequality at one centre, summed over a window of marks. The left side reads a cubic polynomial of the clock at the terminal window. The right side reads one mark, an exponentially small constant and a square at the short leg window, and a deficit against the ordinary response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory
open Bridge Threshold State Long.Cone.Flow
open Height.Wave (Space)
variable {S : Arrival} {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ} {l m j : ℝ}
  {ω κ ζ φ : Space → ℝ} {r : ↥S.box → ℝ} {a b : ↥S.box}

/-- The number of loops that gives the clock the coefficient l. -/
def rounds (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (l : ℝ)
    (ζ : Space → ℝ) : ℕ := ⌈l * total S ν v ζ⌉₊

abbrev weight (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (l : ℝ)
    (ζ : Space → ℝ) (r : ↥S.box → ℝ) : ℝ := left (chance S ν v ζ) (rounds S ν v l ζ) S.q r

/-- The deficit of a marked short pair with loops, below the common bound. -/
def deficit (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (l M : ℝ)
    (κ ζ : Space → ℝ) (x : ↥S.box) : ℝ :=
  M - 2 * ∑ b, ∑ c, κ (place v S.o b.val) * κ (place v S.o c.val) *
    mean S.graph S.q b c (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x)

structure Local (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (l : ℝ)
    (ζ : Space → ℝ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  low : 0 ≤ S.q
  high : S.q ≤ 1
  rate : 1/2 ≤ l
  nonneg : ∀ x, 0 ≤ ζ x
  many : 1 ≤ l * total S ν v ζ

namespace Local

theorem total_pos (h : Local S ν v l ζ) : 0 < total S ν v ζ :=
  pos_of_mul_pos_right (zero_lt_one.trans_le h.many) (by linarith [h.rate])

theorem chance_sum (h : Local S ν v l ζ) : ∑ y, chance S ν v ζ y = 1 := Full.chance_sum S ν v h.total_pos

theorem chance_nonneg (h : Local S ν v l ζ) : 0 ≤ chance S ν v ζ := Full.chance_nonneg S ν v h.free h.nonneg

theorem bounds (h : Local S ν v l ζ) (hr : 0 ≤ r) (hu : r ≤ S.q) :
    0 ≤ weight S ν v l ζ r ∧ weight S ν v l ζ r ≤ 1 ∧
    1 - 2*l*tick S ν v ζ r ≤ weight S ν v l ζ r ∧
    (1-tick S ν v ζ r)^2*(1-2*l*tick S ν v ζ r) ≤ weight S ν v l ζ r ∧
    weight S ν v l ζ r ≤ Real.exp (-(l/2)) + 4*(1-tick S ν v ζ r)^2 := by
  have hm := left_mem h.chance_nonneg h.chance_sum (rounds S ν v l ζ) hr hu h.high
  have hs := spent_mem h.chance_nonneg h.chance_sum hr hu h.high
  have ht := tick_nonneg S ν v h.free h.nonneg hu
  have hl : 0 < l := by linarith [h.rate]
  have he : tick S ν v ζ r / total S ν v ζ = l*tick S ν v ζ r/(l*total S ν v ζ) :=
    (mul_div_mul_left _ _ hl.ne').symm
  have h1 : l*tick S ν v ζ r/(l*total S ν v ζ) ≤ 1 := by
    rw [← he]
    refine le_trans (le_of_eq ?_) hs.2
    rw [tick,Finset.sum_div,Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by rw [chance]; ring
  have hw : weight S ν v l ζ r = (1-l*tick S ν v ζ r/(l*total S ν v ζ))^⌈l*total S ν v ζ⌉₊ := by
    rw [weight,left_tick,he]
    rfl
  refine ⟨hm.1,hm.2,?_,?_,?_⟩ <;> rw [hw]
  · exact power_lower h.many hl.le ht h1
  · exact power_cubic h.many h.rate ht h1
  · exact power_upper h.many hl.le ht h1

theorem integrable (h : Local S ν v l ζ) {f : (↥S.box → ℝ) → ℝ} (hf : Continuous f) (a b : ↥S.box) :
    Integrable (fun t : History ↥S.box => f (t 0)) (Marked.law S.graph S.q a b) :=
  Chain.integrable_end S.graph h.low a b hf

theorem mean_mono (h : Local S ν v l ζ) {f g : (↥S.box → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : ∀ r, 0 ≤ r → r ≤ S.q → f r ≤ g r) (a b : ↥S.box) :
    mean S.graph S.q a b f ≤ mean S.graph S.q a b g :=
  integral_mono_ae (h.integrable hf a b) (h.integrable hg a b)
    ((Marked.law_bound S.graph a b h.low).mono fun _ ht => hh _ ht.1 ht.2)

theorem deficit_mem (h : Local S ν v l ζ) (hκ : ∀ x, 0 ≤ κ x) {M : ℝ} {x : ↥S.box}
    (hM : ∑ b, ∑ c, κ (place v S.o b.val) * κ (place v S.o c.val) * pairResponse S.graph S.q b c x ≤ M) :
    0 ≤ deficit S ν v l M κ ζ x ∧ deficit S ν v l M κ ζ x ≤ M := by
  have hn (b c : ↥S.box) : 0 ≤ mean S.graph S.q b c (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x) :=
    mean_nonneg _ h.low (fun r h₀ h₁ => mul_nonneg (sub_nonneg.mpr (h₁ x)) (h.bounds h₀ h₁).1) b c
  constructor
  · refine sub_nonneg.mpr (le_trans ?_ hM)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hκ _) (hκ _))
    have hp : mean S.graph S.q b c (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x) ≤
        mean S.graph S.q b c fun r => S.q x-r x := by
      refine h.mean_mono (by unfold marked; fun_prop) (by fun_prop) (fun r h₀ h₁ => ?_) b c
      exact mul_le_of_le_one_right (sub_nonneg.mpr (h₁ x)) (h.bounds h₀ h₁).2.1
    have ht : mean S.graph S.q b c (fun r => S.q x-r x) = pairResponse S.graph S.q b c x / 2 :=
      Chain.time_law S.graph h.low b c x
    linarith only [hp,ht]
  · refine sub_le_self _ (mul_nonneg zero_le_two (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (hκ _) (hκ _)) (hn b c)))

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
