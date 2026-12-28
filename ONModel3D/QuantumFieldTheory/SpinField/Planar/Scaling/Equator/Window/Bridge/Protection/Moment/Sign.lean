module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour.Angle

/-! A weight depending only on absolute coordinates leaves the sign
cancellation intact even when it couples different sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Moment

open MeasureTheory Critical.AxialComparison StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Colour (coord localPower)

private theorem rotated (r s : Bool) (η : Spin 2) (c : Fin 2) :
    (rotateSpin (planarSigns r s) η).val c = η.val c * sign (if c = 0 then r else s) :=
  bySign_apply _ _

private theorem signed (r s : Bool) (q : ℝ) (a b : ℕ) (η : Spin 2) :
    localPower q a b (rotateSpin (planarSigns r s) η) =
      localPower q a b η * (sign r ^ a * sign s ^ b) := by
  simp [localPower, coord, rotated, mul_pow]
  ring

variable {I : Type} [Fintype I] (a b : I → ℕ) (q : I → ℝ) (F : (I → Spin 2) → ℝ)

private theorem odd_sign {i : I} (hi : ¬ (Even (a i) ∧ Even (b i))) :
    ∃ u v : I → Bool, (∏ x, sign (u x) ^ a x * sign (v x) ^ b x) = -1 := by
  classical
  have hx : ∃ r s : Bool, sign r ^ a i * sign s ^ b i = -1 := by
    rcases Nat.even_or_odd (a i) with ha | ha
    · have hb := Nat.not_even_iff_odd.mp fun hb => hi ⟨ha,hb⟩
      exact ⟨true, false, by simp [sign, hb.neg_one_pow]⟩
    · exact ⟨false, true, by simp [sign, ha.neg_one_pow]⟩
  obtain ⟨r,s,hrs⟩ := hx
  refine ⟨fun x => if x = i then r else true, fun x => if x = i then s else true, ?_⟩
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simpa only [ite_true] using hrs
  · intro x _ hx
    simp [hx, sign]

theorem zero_of_odd
    (he : ∀ η ξ, (∀ i : I, ∀ c : Fin 2, |(η i).val c| = |(ξ i).val c|) → F η = F ξ)
    {i : I} (hi : ¬ (Even (a i) ∧ Even (b i))) :
    (∫ η : I → Spin 2, F η * ∏ x, localPower (q x) (a x) (b x) (η x) ∂spinProduct 2 I) = 0 := by
  obtain ⟨u,v,huv⟩ := odd_sign a b hi
  have hf (η : I → Spin 2) : F (signAction u v η) = F η := by
    apply he
    intro x c
    change |(rotateSpin (planarSigns (u x) (v x)) (η x)).val c| = _
    have hs (r : Bool) : |sign r| = 1 := by cases r <;> simp [sign]
    rw [rotated, abs_mul, hs, mul_one]
  have hp (η : I → Spin 2) :
      (∏ x, localPower (q x) (a x) (b x) (signAction u v η x)) =
        -(∏ x, localPower (q x) (a x) (b x) (η x)) := by
    change (∏ x, localPower (q x) (a x) (b x) (rotateSpin (planarSigns (u x) (v x)) (η x))) = _
    simp only [signed, Finset.prod_mul_distrib, huv, mul_neg_one]
  have hh := (signAction_preserving u v).integral_comp (signAction u v).measurableEmbedding
    (fun η => F η * ∏ x, localPower (q x) (a x) (b x) (η x))
  simp only [hf, hp, mul_neg, integral_neg] at hh
  linarith only [hh]

theorem nonneg (hF : ∀ η, 0 ≤ F η)
    (he : ∀ η ξ, (∀ i : I, ∀ c : Fin 2, |(η i).val c| = |(ξ i).val c|) → F η = F ξ) :
    0 ≤ ∫ η : I → Spin 2, F η * ∏ x, localPower (q x) (a x) (b x) (η x) ∂spinProduct 2 I := by
  by_cases h : ∀ i, Even (a i) ∧ Even (b i)
  · exact integral_nonneg fun η => mul_nonneg (hF η) (Finset.prod_nonneg fun x _ =>
      mul_nonneg ((h x).1.pow_nonneg _) ((h x).2.pow_nonneg _))
  · obtain ⟨i,hi⟩ := not_forall.mp h
    exact (zero_of_odd a b q F he hi).ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Moment
