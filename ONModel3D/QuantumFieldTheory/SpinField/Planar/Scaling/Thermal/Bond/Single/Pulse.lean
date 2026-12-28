module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Reading

/-! An inner observation can be an ordinary centered,
rescaled two-component magnetic dipole. Truncation preserves
the two supports and commutes with sampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

structure Pulse where
  pair : Infrared.Dipole
  center : ℝ
  gain : ℝ

namespace Pulse

variable (X : Pulse)

def supported (a : ℝ) : Prop :=
  ∀ x, radius x ∉ Set.Ioo (a/4) (a/2) → X.pair.1 x = 0 ∧ X.pair.2 x = 0

def constant : Test := BoundedContinuousFunction.const _ X.center

def trim (n : ℕ) : Test := X.gain • (clip X.pair n - X.constant)

def value (hQ : HasProducts Q) : Magnetic Q :=
  X.gain • (dipole X.pair hQ - probe Q X.constant)

def actual (ν : State) (hS : IsRawField S) (f : RealTest) (b : Spacing) : Observable :=
  X.gain • (Infrared.sample hS (probeUnit ν S f) b X.pair - sample ν hS f b X.constant)

theorem annular (hs : X.supported a) (n : ℕ) : Annular a (X.trim n) := by
  intro ω η he
  have h₁ (i : Fin (2:ℕ+)) : ω (componentTest i X.pair.1) = η (componentTest i X.pair.1) :=
    he _ fun x hx => by rw [componentTest_apply,(hs x hx).1,zero_smul]
  have h₂ (i : Fin (2:ℕ+)) : ω (componentTest i X.pair.2) = η (componentTest i X.pair.2) :=
    he _ fun x hx => by rw [componentTest_apply,(hs x hx).2,zero_smul]
  have hp : X.pair.read ω = X.pair.read η := by simp only [Infrared.Dipole.read,magnetic,h₁,h₂]
  change X.gain * (max (-(n:ℝ)) (min n (X.pair.read ω)) - X.center) =
    X.gain * (max (-(n:ℝ)) (min n (X.pair.read η)) - X.center)
  rw [hp]

theorem trim_error (hQ : HasProducts Q) (n : ℕ) :
    ‖X.value hQ - probe Q (X.trim n)‖ = |X.gain| * ‖dipole X.pair hQ - probe Q (clip X.pair n)‖ := by
  have he : probe Q (X.trim n) =
      X.gain • (probe Q (clip X.pair n) - probe Q X.constant) := by
    rw [trim,probe,map_smul,map_sub]
    rfl
  rw [he,value,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs]

theorem actual_error (ν : State) (hS : IsRawField S) (f : RealTest) (b : Spacing) (n : ℕ) :
    ‖vector ν (X.actual ν hS f b) - read ν hS f b (X.trim n)‖ =
      |X.gain| * ‖Bond.pair ν hS f X.pair b - read ν hS f b (clip X.pair n)‖ := by
  have he : sample ν hS f b (X.trim n) = X.gain •
      (sample ν hS f b (clip X.pair n) - sample ν hS f b X.constant) := rfl
  rw [vector,actual,map_smul,map_sub,read,he,map_smul,map_sub,← smul_sub,
    sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs]
  rfl

end Pulse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end
