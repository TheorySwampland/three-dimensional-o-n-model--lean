module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Word
import Mathlib.Tactic.Ring

/-! The tensor together with distant magnetic insertions on its side of
the reflection plane defines a uniformly bounded vector in the space of
magnetic probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Contact (innerRadius project ScalarTest)
open Plate.Lattice (square Captured)
open scoped InnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {X : ℕ → Table} {F : Entries} {D : ℝ}

private theorem square_scaled (b : Length.Band) (r : ℝ) (X : Ω → ℝ) :
    square b (fun σ => r * X σ) = r^2 * square b X := by
  unfold square
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun σ => by ring)

theorem capture (h : Samples b a z X F D) (hw : Realization S b a z Q)
    (hS : IsRawField S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {n : ℕ} (l : Fin n → Fin 2) {y : Config 2 n}, Below y →
      ∀ i j, Captured S Q (reading F l y i j) 0 (B^n * D) := by
  obtain ⟨K,hK,hs⟩ := word_second
  obtain ⟨L,hL,hc⟩ := row_cost hw hS
  have hK' : 0 ≤ K := zero_le_one.trans hK
  refine ⟨K*L,mul_nonneg hK' hL,?_⟩
  intro n l y hy i j
  refine ⟨b,a,z,_,hw,hy.measured_word h hw.fine l i j,hy.negative_word h hw.fine l i j,?_⟩
  intro ε hε
  filter_upwards [h.tests,h.prediction,Contact.negative_patch hw.fine,hy.windows hw.fine,hc]
    with k ht hp hn hyk hck
  let W := X k i j
  let o := Collision.cell (a k) (axisPoint (-1))
  let d := innerRadius (a k) 1
  let w := Collision.cell (a k) ∘ y
  let V := behind (a k) W
  have hW : ScalarTest (box d) W := ht i j
  have hV : ScalarTest (move o (box d)) V := hW.transport o
  have hT : ∀ x ∈ neighborhood (move o (box d)), x 0 < 0 := by
    simpa only [Contact.patch,one_smul] using hn
  have h₁ := hs (b k) d hck.1 hck.2.1 n l w _ V hV.continuous hV.support hT
    hyk.1 hyk.2.1 hyk.2.2
  have h₂ : (∫ σ, (project (b k) (move o (box d)) V σ)^2 ∂(XY.freeState (b k)).toMeasure) ≤ D^2 :=
    (Contact.project_transport_sq (T := box d) (b k) o hW.continuous).trans_le (hp i j)
  have hh₀ : 0 ≤ leg (XY.freeState (b k)) d := Real.sqrt_nonneg _
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (pow_nonneg (mul_nonneg hK' hh₀) _))
  have hz : Plate.Lattice.polynomial (a k) (z k) 0 = 0 := by
    funext σ
    simp [Plate.Lattice.polynomial]
  rw [hz,sub_zero]
  unfold liftedWord
  rw [square_scaled]
  refine (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)).trans (le_trans ?_
    (le_add_of_nonneg_right hε.le))
  have h₄ : (z k).val * (K * leg (XY.freeState (b k)) d) ≤ K*L := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hck.2.2 hK'
  rw [mul_pow ((K*L)^n) D,← mul_assoc,pow_add,← sq,← mul_pow,← mul_pow (z k).val _ n]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (pow_nonneg (mul_nonneg (z k).property.le (mul_nonneg hK' hh₀)) _) (pow_le_pow_left₀
      (mul_nonneg (z k).property.le (mul_nonneg hK' hh₀)) h₄ n) 2) (sq_nonneg _)

theorem word_vector (h : Samples b a z X F D) (hw : Realization S b a z Q)
    (hS : IsRawField S) (hD : 0 ≤ D) (M : Reflection Q) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (l : Fin n → Fin 2) {y : Config 2 n}, Below y →
      ∀ i j, ∃ χ : M.Space, ‖χ‖ ≤ B ∧ ∀ p, ⟪χ,M.vector p⟫_ℂ = reading F l y i j p := by
  obtain ⟨B,hB,hc⟩ := capture h hw hS
  have hp : 0 ≤ B^n*D := by positivity
  refine ⟨_,hp,fun l y hy i j => ?_⟩
  have hz : Plate.Lattice.lift 0 = 0 := by simp [Plate.Lattice.lift]
  have hb : Bounded M.vector (reading F l y i j) (B^n*D) := by
    simpa only [hz,map_zero,inner_zero_left,sub_zero] using (hc l hy i j).bound hS M hp
  obtain ⟨χ,_,hχ,he⟩ := hb.exists hp
  exact ⟨χ,hχ,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth
end
