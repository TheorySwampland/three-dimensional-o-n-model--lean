module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeAxis

/-! Positivity of the sphere integrals of circular monomials with
additional real labels. If the integral is nonzero, every factor
from the independent site rotations and signs must cancel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Charge (coord continuous_coord)
open scoped ComplexOrder ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {T : Type} {X Y : (T → Spin N) → ℂ}

structure Term (h : i ≠ j) (X : (T → Spin N) → ℂ) : Prop where
  cont : Continuous X
  transform : ∀ ξ : T → Spin N, ∃ c : ℂ, ∀ η, X (alignment h ξ η) = c * X η
  aligned : ∀ ξ, 0 ≤ X (alignment h ξ ξ)

namespace Term

theorem one (h : i ≠ j) : Term h (fun _ : T → Spin N => 1) :=
  ⟨continuous_const,fun _ => ⟨1,fun _ => (one_mul _).symm⟩,fun _ => zero_le_one⟩

theorem positive (h : i ≠ j) (x : T) : Term h (fun η => coord i j (η x)) := by
  refine ⟨(continuous_coord i j).comp (continuous_apply x),?_,?_⟩
  · exact fun ξ => ⟨_,fun η => coord_alignSpin h (ξ x) (η x)⟩
  · intro ξ
    exact (coord_alignSpin_self h (ξ x)).symm ▸ Complex.zero_le_real.mpr (norm_nonneg _)

variable {h : i ≠ j}

theorem conjugate (hX : Term h X) : Term h (fun η => conj (X η)) := by
  refine ⟨Complex.continuous_conj.comp hX.cont,?_,?_⟩
  · intro ξ
    obtain ⟨c,hc⟩ := hX.transform ξ
    exact ⟨conj c,fun η => by rw [hc,map_mul]⟩
  · intro ξ
    have hi := hX.aligned ξ
    rw [Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp hi).2.symm]
    exact hi

theorem other (h : i ≠ j) (x : T) {k : Fin N} (hi : k ≠ i) (hj : k ≠ j) :
    Term h (fun η => ((η x).val k : ℂ)) := by
  have hc : Continuous fun η : T → Spin N => (η x).val k :=
    (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  refine ⟨Complex.continuous_ofReal.comp hc,?_,?_⟩
  · intro ξ
    refine ⟨↑(if (ξ x).val k < 0 then (-1:ℝ) else 1),fun η => ?_⟩
    change (↑((rotateSpin (alignSpin h (ξ x)) (η x)).val k) : ℂ) = _
    rw [other_alignSpin _ _ _ hi hj,Complex.ofReal_mul]
  · intro ξ
    change (0:ℂ) ≤ ↑((rotateSpin (alignSpin h (ξ x)) (ξ x)).val k)
    rw [other_alignSpin_self _ _ hi hj]
    exact Complex.zero_le_real.mpr (abs_nonneg _)

theorem mul (hX : Term h X) (hY : Term h Y) : Term h (fun η => X η * Y η) := by
  refine ⟨hX.cont.mul hY.cont,?_,fun ξ => mul_nonneg (hX.aligned ξ) (hY.aligned ξ)⟩
  intro ξ
  obtain ⟨a,ha⟩ := hX.transform ξ
  obtain ⟨b,hb⟩ := hY.transform ξ
  exact ⟨a*b,fun η => by rw [ha,hb,mul_mul_mul_comm]⟩

theorem integral_nonneg [Fintype T] (hX : Term h X) :
    0 ≤ ∫ η, X η ∂spinProduct N T := by
  by_cases hz : (∫ η, X η ∂spinProduct N T) = 0
  · exact hz.ge
  apply MeasureTheory.integral_nonneg
  intro ξ
  obtain ⟨c,hc⟩ := hX.transform ξ
  have he := (alignment_preserving h ξ).integral_comp (alignment h ξ).measurableEmbedding X
  simp only [hc,integral_const_mul] at he
  have h1 : c = 1 := mul_right_cancel₀ hz (he.trans (one_mul _).symm)
  have ha := hX.aligned ξ
  rwa [hc,h1,one_mul] at ha

end Term
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge
end
