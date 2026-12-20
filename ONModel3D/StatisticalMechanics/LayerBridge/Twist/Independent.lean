module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Pin
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Orthogonal

/-! Under product Haar measure the peak normalizations of disjoint sets
factor, ising-ii/annulus/twist.md, lines 84–110. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open MeasureTheory PhaseDiagram

variable {I : Type} [Fintype I] [DecidableEq I] {S T : Finset I}
    {F G : (I → Circle) → ℝ}

theorem pinned_of_disjoint (h : Disjoint S T)
    (hd : ∀ z w, (∀ i ∈ T, z i = w i) → G z = G w) (a : I → Circle) :
    pinned S G a = ∫ z, G z ∂XY.product I := by
  refine integral_congr_ae (ae_of_all _ fun z => hd (fixAngles S a z) z ?_)
  exact fun i hi => ite_eq_right (Finset.disjoint_left.mp h.symm hi)

theorem integral_independent (h : Disjoint S T) (hF : Continuous F) (hG : Continuous G)
    (hdF : ∀ z w, (∀ i ∈ S, z i = w i) → F z = F w)
    (hdG : ∀ z w, (∀ i ∈ T, z i = w i) → G z = G w) :
    (∫ z, F z * G z ∂XY.product I) =
      (∫ z, F z ∂XY.product I) * ∫ z, G z ∂XY.product I := by
  rw [← integral_pinned S hG hF hdF]
  simp only [pinned_of_disjoint h hdG, integral_mul_const]

omit [Fintype I] [DecidableEq I] in
theorem peak_congr (S : Finset I) (a : Circle) (n : ℕ) (z w : I → Circle)
    (he : ∀ i ∈ S, z i = w i) : peak S a n z = peak S a n w :=
  Finset.prod_congr rfl fun i hi => by rw [he i hi]

theorem integral_peak_mul (h : Disjoint S T) (a b : Circle) (n : ℕ) :
    (∫ z, peak S a n z * peak T b n z ∂XY.product I) =
      (∫ z, peak S a n z ∂XY.product I) * ∫ z, peak T b n z ∂XY.product I :=
  integral_independent h (continuous_peak S a n) (continuous_peak T b n)
    (peak_congr S a n) (peak_congr T b n)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
