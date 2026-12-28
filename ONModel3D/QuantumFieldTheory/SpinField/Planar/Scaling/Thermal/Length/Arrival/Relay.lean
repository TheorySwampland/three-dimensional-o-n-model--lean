module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Pair

/-! Reduce the relay estimate to three ordinary estimates in the
remaining graph. In particular there is no four-point hypothesis
on the graph left after a first entrance. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival

open NonGaussian.Bridge
open scoped ENNReal

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Graph I E)
  {q : I → ℝ} {a b : I} {A B : I → Prop} {s K : ℝ} {S : Finset α} {F : α → I}

/-- The single-bridge changes of endpoint and the ordinary window
estimate only involve the two-point functions at the actual radii. -/
structure Local (r : I → ℝ) (j b : I) (B : I → Prop) (S : Finset α) (F : α → I)
    (s K : ℝ) : Prop where
  reach : (visit G r j b B).toReal * s ≤ K * product G r j b S F
  connect : product G r j b S F ≤ K * response G r j b * s
  size : window G r S F ≤ K * s

theorem square (hs : 0 < s) (h : Local G q a b B S F s K) :
    (visit G q a b B).toReal^2 * s ≤ (2*K^3) * response G q a b * average G S F a b q := by
  have hr := response_nonneg G q a b
  have hf := average_nonneg G S F a b q
  have hu := (product_sq G q a b S F).trans (mul_le_mul_of_nonneg_left
    (add_le_add h.connect (mul_le_mul_of_nonneg_left h.size hr)) hf)
  apply le_of_mul_le_mul_right _ hs
  calc
    _ = ((visit G q a b B).toReal * s)^2 := by ring
    _ ≤ (K * product G q a b S F)^2 :=
      pow_le_pow_left₀ (mul_nonneg ENNReal.toReal_nonneg hs.le) h.reach 2
    _ ≤ _ := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hu (sq_nonneg K)).trans_eq (by ring)

/-- The enlarged hit and the four-point measurement are both
reassembled on the original graph. The inequalities need only hold
at the first entrance, so they do not constrain arbitrary histories. -/
theorem relay (hq : 0 ≤ q) (ha : ¬ A a) (h : ∀ i, B i → A i)
    (hf : ∀ x ∈ S, A (F x)) (hs : 0 < s) (hK : 0 ≤ K)
    (hl : ∀ j r, Entered G q A j r → Local G r j b B S F s K) :
    (visit G q a b B).toReal^2 * s ≤
      (2*K^3) * (visit G q a b A).toReal * average G S F a b q :=
  quadratic G hq ha h hs.le (by positivity) (average_nonneg G S F a b q)
    (fun j => (average_continuous G S F j b).measurable)
    (fun j r => average_nonneg G S F j b r)
    (average_rejoin G hq hf).le (fun j r he => square G hs (hl j r he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
