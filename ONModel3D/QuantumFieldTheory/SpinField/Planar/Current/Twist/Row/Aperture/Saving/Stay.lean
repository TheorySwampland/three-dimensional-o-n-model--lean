module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Excess

/-! Pay every rejected marked bridge before taking the free volume
limit. The terminal assignments have identical endpoint windows,
so their two sums coincide exactly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay

open NonGaussian Bridge Scaling.Record
open IntegerCharge.Growth.History (State)
open scoped ENNReal Classical

private theorem assignment {I : Type} (s : Finset I) (c : ℝ≥0∞) (J F : I × I → ℝ≥0∞)
    (h : ∀ U ∈ s ×ˢ s, J U ≤ F U + F U.swap) :
    c * (∑ U ∈ s ×ˢ s, 2 * J U) ≤ 4 * (c * ∑ U ∈ s ×ˢ s, F U) := by
  have he : (∑ U ∈ s ×ˢ s, F U.swap) = ∑ U ∈ s ×ˢ s, F U := by
    rw [Finset.sum_product,Finset.sum_product,Finset.sum_comm]
    rfl
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum h) _) _).trans_eq ?_
  rw [Finset.sum_add_distrib,he,← two_mul,← mul_assoc 2,mul_left_comm c]
  norm_num

variable {N j l : ℕ} {ν : State} {V : Contact.Annulus} {τ L R S : ℝ} {x : Cell N}

theorem at_mark (hx : x.val ∈ Contact.region V j) (hL : L ≤ (2:ℝ)^(j-l))
    (hLS : L ≤ S) (hS : S ≤ (2:ℝ)^j) (hm : 0 ≤ τ * Contact.clock ν j) (hR : 0 ≤ R)
    (hs : S ≤ V.a/2 * 2^j) :
    Amplitude.penalty ν V N j S L ((2:ℝ)^(j-l)) (τ * Contact.clock ν j) x ≤
      4 * (ENNReal.ofReal (Contact.unit ν j) * ∑ U ∈ ends V N j x.val, fee ν V j l τ R S x U) :=
  assignment (rim V N j x.val) (ENNReal.ofReal (Contact.unit ν j))
    (Amplitude.missed (Chosen.graph N) (ball x.val L) (ball x.val S)
      (separated x.val ((2:ℝ)^(j-l)) S (τ * Contact.clock ν j)) x)
    (fee ν V j l τ R S x) (two_fee hx hL hLS hS hm hR hs)

theorem bound (hν : IsFreeBoundaryState betaChi ν) (V : Contact.Annulus) :
    Cover.PenaltyBound ν V := by
  intro N j d l C τ S L hdl _ _ hτ _ hL hR hS hs hc
  have hr : 0 < (2:ℝ)^(j-d) := by positivity
  have hLS : L ≤ S := by
    have he : (2:ℝ)^(j-l) ≤ 2^(j-d) := pow_le_pow_right₀ one_le_two
      (Nat.sub_le_sub_left hdl j)
    linarith only [hL,hR,hr,he]
  have hm := (mul_pos hτ (Contact.clock_pos hν j)).le
  have hu : 0 ≤ 2 * (2:ℝ)^(j-d) := by positivity
  refine (Finset.sum_le_sum fun x hx =>
    at_mark (Finset.mem_filter.mp hx).2 hL hLS hS hm hu hs).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_right
  simp only [fee,Finset.sum_add_distrib,mul_add]
  refine add_le_add (add_le_add ?_ (Amplitude.high_sum ν V j l τ N))
    (Amplitude.return_sum ν V N j _ S)
  exact tile hc hτ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay
