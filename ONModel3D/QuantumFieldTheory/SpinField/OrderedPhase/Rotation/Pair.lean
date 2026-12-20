module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.CubicBump
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolarization

/-! Two-point data for a real smeared field. The reflection inequality
uses complex weights on real smearings. It does not require any
positivity of the unsmeared two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Rotation

open Critical (RealTest)

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (CubicLabel FieldMirror shiftProbe shiftProbe_apply)
open scoped ComplexOrder

abbrev Pair := RealTest → RealTest → ℝ

def fieldPair {N : ℕ+} (μ : FieldLaw N) (b : SpinSpace N) : Pair := fun f g =>
  ∫ ω, ω (directionTest b f) * ω (directionTest b g) ∂μ.toMeasure

def Stationary (P : Pair) : Prop :=
  ∀ (z : Point 2) (f g : RealTest), P (shiftProbe z f) (shiftProbe z g) = P f g

def Cubic (P : Pair) : Prop :=
  ∀ (a : CubicLabel) (f g : RealTest), P (a.orbitProbe f) (a.orbitProbe g) = P f g

def MirrorPositive (P : Pair) (m : FieldMirror) : Prop :=
  ∀ (I : Type) [Fintype I] (c : I → ℂ) (f : I → RealTest),
    (∀ j, HasCompactSupport (⇑(f j))) →
    (∀ j x, m.level x ≤ 0 → f j x = 0) →
    0 ≤ ∑ j, ∑ k, star (c j) * c k * (P (m.reflectTest (f j)) (f k) : ℂ)

def smear (P : Pair) (f : RealTest) (x : Point 2) : ℝ := P f (shiftProbe x f)

def smoothed (P : Pair) (r : ℝ) (hr : 0 < r) : Point 2 → ℝ := smear P (cubicBump r hr)

variable {P : Pair} {N : ℕ+}

theorem Stationary.pair_shift (h : Stationary P) (f : RealTest) (x y : Point 2) :
    P (shiftProbe x f) (shiftProbe y f) = smear P f (y - x) := by
  have he : shiftProbe x (shiftProbe (y - x) f) = shiftProbe y f := by
    ext z
    rw [shiftProbe_apply,shiftProbe_apply,shiftProbe_apply,sub_sub_sub_cancel_right]
  rw [smear,← h x f,he]

theorem fieldPair_symm (μ : FieldLaw N) (b : SpinSpace N) (f g : RealTest) :
    fieldPair μ b f g = fieldPair μ b g f := by
  apply integral_congr_ae
  filter_upwards with ω
  exact mul_comm _ _

theorem Cubic.smoothed (h : Cubic P) (r : ℝ) (hr : 0 < r) (a : CubicLabel) (x : Point 2) :
    Rotation.smoothed P r hr (a.pointEquiv x) = Rotation.smoothed P r hr x := by
  have hf : a.orbitProbe (cubicBump r hr) = cubicBump r hr :=
    by
      ext x
      rw [CubicLabel.orbitProbe_apply,cubicBump_invariant]
  have hg : a.orbitProbe (shiftProbe (a.pointEquiv x) (cubicBump r hr)) =
      shiftProbe x (cubicBump r hr) := by
    ext y
    rw [CubicLabel.orbitProbe_apply,shiftProbe_apply,← map_sub,cubicBump_invariant,
      shiftProbe_apply]
  unfold Rotation.smoothed smear
  rw [← h a (cubicBump r hr) _,hf,hg]

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
