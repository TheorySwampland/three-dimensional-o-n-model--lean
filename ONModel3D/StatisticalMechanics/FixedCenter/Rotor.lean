module

public import ONModel3D.StatisticalMechanics.FixedCenter.Word
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Coordinate
import all ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Rotor

/-! Integer charges for the circle words of center-plane/twoblock.md,
lines 9–20. A conjugated letter contributes the inverse evaluation. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

variable {V : Type}

private theorem word_rotor (p : Letters V) :
    ∃ q : XY.Charge V, ∀ z : V → Circle, word p (rotorDir ∘ z) = (q z : ℂ) := by
  induction p with
  | nil => exact ⟨1, fun _ => rfl⟩
  | cons ib p ih =>
    obtain ⟨i, b⟩ := ib
    obtain ⟨q, hq⟩ := ih
    refine ⟨(if b then (XY.evaluation i)⁻¹ else XY.evaluation i) * q, fun z => ?_⟩
    rw [word, hq]
    simp only [letter, Function.comp_apply, rotorDir, mul_comm Complex.I, Complex.re_add_im]
    cases b
    · rfl
    · exact congrArg (· * (q z : ℂ)) (Circle.coe_inv_eq_conj (z i)).symm

theorem angular_rotor (p : Letters V) :
    ∃ q : XY.Charge V, angular rotorDir p = ⇑(XY.realTest q 1) := by
  obtain ⟨q, hq⟩ := word_rotor p
  refine ⟨q, funext fun z => ?_⟩
  simp only [angular, cosine, hq, XY.realTest, ContinuousMap.coe_mk, mul_one]
  rfl

theorem ordered_rotors : Ordered rotors := by
  constructor
  · intro V E _ _ x y J h hJ hh p
    obtain ⟨q, hq⟩ := angular_rotor p
    change Monotone (average XY.uniform rotorDir x y J h (angular rotorDir p))
    rw [hq, rotor_average_real]
    exact monotone_rotorMean x y hJ hh q
  · intro V E _ _ x y J h hJ hh p u
    obtain ⟨q, hq⟩ := angular_rotor p
    change average XY.uniform rotorDir x y J h (angular rotorDir p) u ∈ Set.Icc (0 : ℝ) 1
    rw [hq, rotor_average_real]
    exact rotorMean_mem x y hJ hh q u
  · intro V E _ _ x y J h hJ hh p i u
    obtain ⟨q, hq⟩ := angular_rotor p
    change average XY.uniform rotorDir x y J h (angular rotorDir p) u *
        average XY.uniform rotorDir x y J h (face rotorDir i) u ≤
      average XY.uniform rotorDir x y J h (angular rotorDir p * face rotorDir i) u
    rw [hq, rotor_face, rotor_average_real, rotor_average_real, rotor_average]
    exact rotorMean_association x y hJ hh q (XY.evaluation i) u

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
