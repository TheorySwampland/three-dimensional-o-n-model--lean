module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Switch

/-!
# Recovering the entire test on a successful table

If at most one transverse cluster reaches both walls, the representatives
can be chosen to reflect the whole inner wall together. Averaging a
reading with its conjugate leaves its integral unchanged up to the same
factor of two under each free law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge MeasureTheory NonGaussian
open LayerBridge.Twist (graphWeight quarter Separates)

variable {A D Ω T O : Finset Site} {s L : ℕ} {ω : BondState A} {q : Site → Site}
  {F : (↥Ω → Circle) → ℝ} {C : ℝ} (o : ↥Ω)

theorem Representatives.even_flip (h : Representatives ω 1 s L q)
    (hs : ∀ z w, (∀ i ∈ region Ω (cubeWall s), z i = w i) → F z = F w)
    (a : ↥Ω → Circle) (r : ↥Ω → Bool) : even F (flip (lift o q) r a) = even F a := by
  obtain ⟨z, hz⟩ := h.common
  let b := flip (lift o q) r a
  have he (i) (hi : i ∈ region Ω (cubeWall s)) :
      b i = reflect (r (WallGate.index o z)) (a i) := by
    simp only [b, flip, lift, hz _ (mem_region.mp hi)]
  change F b + F b⁻¹ = F a + F a⁻¹
  cases hr : r (WallGate.index o z)
  · have ha (i) (hi : i ∈ region Ω (cubeWall s)) : b i = a⁻¹ i := by
      rw [he i hi, hr]
      rfl
    have hb (i) (hi : i ∈ region Ω (cubeWall s)) : b⁻¹ i = a i := by
      simp only [Pi.inv_apply, ha i hi, inv_inv]
    rw [hs _ _ ha, hs _ _ hb, add_comm]
  · have ha (i) (hi : i ∈ region Ω (cubeWall s)) : b i = a i := by
      rw [he i hi, hr]
      rfl
    rw [hs _ _ ha, hs b⁻¹ a⁻¹ (fun i hi => congrArg Inv.inv (ha i hi))]

theorem Representatives.record (h : Representatives ω 1 s L q)
    (hw : cubeWall L ⊆ A) (hi : cubeWall s ⊆ A) (ha : A ⊆ D) (hd : D ⊆ Ω)
    (hc : Continuous F) (hp : ∀ a, 0 ≤ F a)
    (hs : ∀ z w, (∀ i ∈ region Ω (cubeWall s), z i = w i) → F z = F w) :
    IsRecord (region Ω A) (region Ω (cubeWall L)) (first o) (last o)
      (XY.freeCoupling betaChi D Ω) (lift o q) (even F * sample Ω (Arm.kernel ω)) := by
  have ha' := ha.trans hd
  have he : Continuous (even F) := hc.add (hc.comp continuous_inv)
  refine ⟨h.maps o hw ha', fun a => mul_nonneg (add_nonneg (hp _) (hp _))
    (Arm.kernel_nonneg _ _), he.mul (continuous_sample (Arm.continuous_kernel ω)), ?_, ?_, ?_⟩
  · intro z w e
    have hu := fun i h => e i (region_mono hi h)
    exact congrArg₂ (· * ·) (congrArg₂ (· + ·) (hs z w hu)
      (hs z⁻¹ w⁻¹ (fun i h => congrArg Inv.inv (hu i h))))
      (sample_depends ha' (Arm.kernel_support ω) z w e)
  · intro a h0
    exact h.compatible o ha' (mul_ne_zero_iff.mp h0).2
  · intro a r
    rw [Pi.mul_apply, Pi.mul_apply, h.even_flip o hs, mul_assoc, mul_assoc]
    exact congrArg (even F a * ·) (h.likelihood o ha hd a r)

theorem vertical_average (hw : cubeWall L ⊆ A) (hi : cubeWall s ⊆ A)
    (hne : (cubeWall L).Nonempty) (ha : A ⊆ D) (hd : D ⊆ Ω)
    (h : Boundary (region Ω A) (first o) (last o) (XY.freeCoupling betaChi D Ω)
      (region Ω (cubeWall L)))
    (H : Separates (first o) (last o) (XY.freeCoupling betaChi Ω Ω) (XY.freeCoupling betaChi D Ω)
      (region Ω A) (region Ω O) (region Ω T))
    (hC : 0 ≤ C) (hpin : PinBound (induced betaChi o D) (region Ω A) (region Ω T) C)
    (hω : ¬ TwoCrossings s L ω 1) (hc : Continuous F) (hp : ∀ a, 0 ≤ F a)
    (hs : ∀ z w, (∀ i ∈ region Ω (cubeWall s), z i = w i) → F z = F w) :
    Twist.average (induced betaChi o D) (F * sample Ω (Arm.kernel ω)) ≤
      C^2 * Twist.average (induced betaChi o Ω) (F * sample Ω (Arm.kernel ω)) := by
  obtain ⟨q, hq⟩ := representatives hne hω
  have ht := (hq.record o hw hi ha hd hc hp hs).average_le h H hC hpin
  change Twist.average (induced betaChi o D) (even F * sample Ω (Arm.kernel ω)) ≤
    C^2 * Twist.average (induced betaChi o Ω) (even F * sample Ω (Arm.kernel ω)) at ht
  rw [average_even o (ha.trans hd) ω hc, average_even o (ha.trans hd) ω hc,
    mul_left_comm (C^2)] at ht
  exact le_of_mul_le_mul_left ht zero_lt_two

theorem average_turn (ha : A ⊆ Ω) (ω : BondState A) (D : Finset Site)
    (F : (↥Ω → Circle) → ℝ) :
    Twist.average (induced betaChi o D) ((F ∘ turn) * sample Ω (Arm.kernel (swap ω))) =
      Twist.average (induced betaChi o D) (F * sample Ω (Arm.kernel ω)) := by
  have he : (F ∘ turn) * sample Ω (Arm.kernel (swap ω)) =
      fun a => (F * sample Ω (Arm.kernel ω)) (turn a) := by
    funext a
    simp only [Pi.mul_apply, Function.comp_apply, kernel_turn o ha]
  rw [he]
  exact average_div _ _ _ quarter _

theorem good_average (hw : cubeWall L ⊆ A) (hi : cubeWall s ⊆ A)
    (hne : (cubeWall L).Nonempty) (ha : A ⊆ D) (hd : D ⊆ Ω)
    (h : Boundary (region Ω A) (first o) (last o) (XY.freeCoupling betaChi D Ω)
      (region Ω (cubeWall L)))
    (H : Separates (first o) (last o) (XY.freeCoupling betaChi Ω Ω) (XY.freeCoupling betaChi D Ω)
      (region Ω A) (region Ω O) (region Ω T))
    (hC : 0 ≤ C) (hpin : PinBound (induced betaChi o D) (region Ω A) (region Ω T) C)
    (hω : ¬ Bad s L ω) (hc : Continuous F) (hp : ∀ a, 0 ≤ F a)
    (hs : ∀ z w, (∀ i ∈ region Ω (cubeWall s), z i = w i) → F z = F w) :
    Twist.average (induced betaChi o D) (F * sample Ω (Arm.kernel ω)) ≤
      C^2 * Twist.average (induced betaChi o Ω) (F * sample Ω (Arm.kernel ω)) := by
  by_cases hv : TwoCrossings s L ω 1
  · have hz : ¬ TwoCrossings s L ω 0 := by
      intro h0
      exact hω (fun i => by fin_cases i; exact h0; exact hv)
    have hs' (z w) (he : ∀ i ∈ region Ω (cubeWall s), z i = w i) :
        (F ∘ turn) z = (F ∘ turn) w :=
      hs _ _ (fun i h => congrArg (quarter / ·) (he i h))
    have ht := vertical_average o hw hi hne ha hd h H hC hpin
      (mt (twoCrossings_swap ω).mp hz) (hc.comp continuous_turn) (fun a => hp _) hs'
    rwa [average_turn o (ha.trans hd), average_turn o (ha.trans hd)] at ht
  · exact vertical_average o hw hi hne ha hd h H hC hpin hv hc hp hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
