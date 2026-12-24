module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Tower
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! A reading with a nonzero charge in a plane without field has zero mean,
arm/conditional.md, lines 24–38. The charge is read under a common rotation
of the angles, and all other coordinates may carry a real field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {U : (I → Spin N) → ℝ}

/-- The charged coordinate `X - iZ`. -/
def anticharge (a b : Fin N) (s : Spin N) : ℂ := (s.val a : ℂ) - Complex.I * (s.val b : ℂ)

theorem continuous_anticharge (a b : Fin N) : Continuous (anticharge a b) :=
  (Complex.continuous_ofReal.comp ((EuclideanSpace.proj a).continuous.comp
    continuous_subtypeVal)).sub (continuous_const.mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj b).continuous.comp continuous_subtypeVal)))

omit [Fintype I] in
theorem anticharge_place (hab : a ≠ b) (σ : I → Spin N) (x : I → Circle) (i : I) :
    anticharge a b (place hab σ x i) = (radius a b (σ i) : ℂ) * ((x i)⁻¹ : Circle) := by
  rw [anticharge, place_first, place_second, Circle.coe_inv_eq_conj]
  apply Complex.ext <;> simp [XY.re, XY.im]

theorem weight_common (u v : E → I) (A : E → ℝ) (c : Circle) (x : I → Circle) :
    XY.angleWeight (charge u v) (Sum.elim A 0) 1 ((fun _ => c) * x) =
      XY.angleWeight (charge u v) (Sum.elim A 0) 1 x := by
  simp [XY.angleWeight]

omit [Fintype E] in
theorem integral_joined_complex (hab : a ≠ b) {F : (I → Spin N) → ℂ} (hF : Continuous F) :
    (∫ σ, F σ ∂prior I N) =
      ∫ ω, ∫ x, F (joined I hab (ω,x)) ∂XY.product I ∂discProduct a b I := by
  have hs : SigmaFinite (discProduct a b I) := inferInstance
  have hf : SFinite (discProduct a b I) := @instSFiniteOfSigmaFinite _ _ _ hs
  have hm : Measure.map (joined I hab) ((discProduct a b I).prod (XY.product I)) = prior I N :=
    (joined_preserving I hab).map_eq
  rw [← hm, integral_map (continuous_joined I hab).measurable.aemeasurable hF.aestronglyMeasurable]
  exact integral_prod _ ((hF.comp (continuous_joined I hab)).integrable_of_hasCompactSupport
    (.of_compactSpace _))

/-- The integral of a charged reading vanishes. -/
theorem integral_charged (hab : a ≠ b) (hU : Visible hab U) (hc : Continuous U)
    {F : (I → Spin N) → ℂ} (hF : Continuous F) (c : Circle) {l : ℂ} (hl : l ≠ 1)
    (hr : ∀ σ x, F (place hab σ ((fun _ => c) * x)) = l * F (place hab σ x)) :
    (∫ σ, F σ * (Real.exp (energy a u v J 0 U σ) : ℂ) ∂prior I N) = 0 := by
  let W (σ : I → Spin N) : ℂ := (Real.exp (energy a u v J 0 U σ) : ℂ)
  have hw : Continuous W := Complex.continuous_ofReal.comp (continuous_energy hc).rexp
  have hz (ω : I → Disc a b) :
      (∫ x, F (joined I hab (ω,x)) * W (joined I hab (ω,x)) ∂XY.product I) = 0 := by
    let σ := joined I hab (ω,1)
    have hj (x : I → Circle) : joined I hab (ω,x) = place hab σ x :=
      (place_joined hab ω 1 x).symm
    simp only [hj]
    have hW (x : I → Circle) : W (place hab σ ((fun _ => c) * x)) = W (place hab σ x) := by
      unfold W
      rw [exp_energy_place hab hU, exp_energy_place hab hU]
      have hk : coupling a b u v J 0 σ =
          Sum.elim (fun e => J e * (radius a b (σ (u e)) * radius a b (σ (v e)))) 0 := by
        funext k
        cases k <;> simp [coupling]
      rw [hk, weight_common]
    have h := integral_mul_left_eq_self (μ := XY.product I)
      (fun x => F (place hab σ x) * W (place hab σ x)) (fun _ => c)
    simp only [hr, hW, mul_assoc, integral_const_mul] at h
    have he : (l - 1) * ∫ x, F (place hab σ x) * W (place hab σ x) ∂XY.product I = 0 := by
      rw [sub_mul, one_mul, h, sub_self]
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hl)
  have h := integral_joined_complex hab (F := fun σ => F σ * W σ) (hF.mul hw)
  simp only [hz, integral_zero] at h
  exact h

/-- The same for a positive integer number of charges. -/
theorem integral_charged_pow (hab : a ≠ b) (hU : Visible hab U) (hc : Continuous U)
    {F : (I → Spin N) → ℂ} (hF : Continuous F) {n : ℕ} (hn : n ≠ 0)
    (hr : ∀ (c : Circle) σ x, F (place hab σ ((fun _ => c) * x)) =
      ((c⁻¹ : Circle) : ℂ)^n * F (place hab σ x)) :
    (∫ σ, F σ * (Real.exp (energy a u v J 0 U σ) : ℂ) ∂prior I N) = 0 := by
  refine integral_charged hab hU hc hF (Circle.exp (Real.pi / n)) ?_ (hr _)
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← Circle.exp_neg, Circle.coe_exp, ← Complex.exp_natCast_mul]
  have he : (n : ℂ) * (((-(Real.pi / n) : ℝ) : ℂ) * Complex.I) = -(Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [he, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

omit [Fintype I] in
theorem anticharge_common (hab : a ≠ b) (σ : I → Spin N) (x : I → Circle) (c : Circle) (i : I) :
    anticharge a b (place hab σ ((fun _ => c) * x) i) =
      ((c⁻¹ : Circle) : ℂ) * anticharge a b (place hab σ x i) := by
  rw [anticharge_place, anticharge_place, Pi.mul_apply, mul_inv, Circle.coe_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
