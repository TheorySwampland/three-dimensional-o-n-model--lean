module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorBlock

/-! The circle direction for continuity/small.md, lines 35, 68–70 and 87–92.
Each reading is a real character. The three-site reading uses the two
ratios with the middle spin as their common denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open StatisticalMechanics.PhaseDiagram
open scoped unitInterval

def rotorDir (b : Circle) : ℝ × ℝ := ((b : ℂ).re, (b : ℂ).im)

theorem continuous_rotorDir : Continuous rotorDir :=
  XY.continuous_re.prodMk XY.continuous_im

theorem pair_rotorDir_self (b : Circle) : pair (rotorDir b) (rotorDir b) = 1 := by
  change XY.re b * XY.re b + XY.im b * XY.im b = 1
  rw [← XY.real_div]
  simp [XY.re]

variable {V E : Type}

private theorem rotor_face (i : V) : face rotorDir i = ⇑(XY.realTest (XY.evaluation i) 1) := by
  funext z
  simp only [XY.realTest, ContinuousMap.coe_mk, mul_one]
  rfl

private theorem rotor_edge (i j : V) (z : V → Circle) :
    edge rotorDir i j z = XY.re (z i / z j) :=
  (XY.real_div _ _).symm

private theorem rotor_triple (i j k : V) (z : V → Circle) :
    triple rotorDir i j k z = XY.re ((z i / z j) * (z k / z j)) := by
  have he : XY.re (z j / z k) = XY.re (z k / z j) := by
    rw [XY.real_div, XY.real_div, mul_comm (XY.re (z j)), mul_comm (XY.im (z j))]
  have h := XY.real_add_pair (z i / z j) (z k / z j) 1
  simp only [mul_one, div_div_div_cancel_right] at h
  rw [triple, rotor_edge, rotor_edge, rotor_edge, he]
  exact sub_eq_iff_eq_add'.mpr h.symm

private theorem rotor_word {F : (V → Circle) → ℝ} (hF : Word rotorDir F) :
    ∃ p : XY.Charge V, F = ⇑(XY.realTest p 1) := by
  cases hF with
  | face i => exact ⟨_, rotor_face i⟩
  | edge i j =>
    refine ⟨XY.evaluation i / XY.evaluation j, funext fun z => ?_⟩
    simp only [XY.realTest, ContinuousMap.coe_mk, mul_one, rotor_edge]
    rfl
  | triple i j k =>
    refine ⟨(XY.evaluation i / XY.evaluation j) * (XY.evaluation k / XY.evaluation j),
      funext fun z => ?_⟩
    simp only [XY.realTest, ContinuousMap.coe_mk, mul_one, rotor_triple]
    rfl

variable [Fintype V] [Fintype E] (x y : E → V) {J : E → ℝ} {h : V → ℝ}

private theorem rotor_factor (u : V → I) (z : V → Circle) :
    factor rotorDir x y J h u z =
      XY.angleWeight (rotorCharge x y) (strength x y J h u) 1 z := by
  simp only [factor, XY.angleWeight, Fintype.sum_sum_type, strength, rotorCharge, Sum.elim_inl,
    Sum.elim_inr, Pi.one_apply, mul_one, rotor_edge]
  rfl

private theorem rotor_normalizer :
    normalizer XY.uniform rotorDir x y J h = rotorZ x y J h := by
  funext u
  simp only [normalizer, rotorZ, XY.partition, rotor_factor]

private theorem rotor_average (F : (V → Circle) → ℝ) (u : V → I) :
    average XY.uniform rotorDir x y J h F u =
      XY.angleAverage (rotorCharge x y) (strength x y J h u) 1 F := by
  simp only [average, XY.angleAverage, rotor_normalizer, rotor_factor]
  rfl

private theorem rotor_average_real (p : XY.Charge V) :
    average XY.uniform rotorDir x y J h (XY.realTest p 1) = rotorMean x y J h p :=
  funext fun u => rotor_average x y _ u

theorem rotor_direction (hJ : 0 ≤ J) (hh : 0 ≤ h) : Direction XY.uniform rotorDir x y J h := by
  constructor
  · rw [rotor_normalizer]
    exact rotor_block x y hJ hh
  · intro F hF
    obtain ⟨p, rfl⟩ := rotor_word hF
    rw [rotor_average_real]
    exact continuous_rotorMean x y J h p
  · intro F hF
    obtain ⟨p, rfl⟩ := rotor_word hF
    rw [rotor_average_real]
    exact monotone_rotorMean x y hJ hh p
  · intro F hF
    obtain ⟨p, rfl⟩ := rotor_word hF
    rw [rotor_average_real]
    exact rotorMean_mem x y hJ hh p
  · intro F hF i u
    obtain ⟨p, rfl⟩ := rotor_word hF
    rw [rotor_face, rotor_average_real, rotor_average_real, rotor_average]
    exact rotorMean_association x y hJ hh p (XY.evaluation i) u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
