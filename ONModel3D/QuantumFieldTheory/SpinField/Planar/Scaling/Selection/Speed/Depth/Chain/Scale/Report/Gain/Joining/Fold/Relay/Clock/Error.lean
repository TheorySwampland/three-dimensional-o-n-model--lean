module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Choose the common ring precision only after fixing the target contraction and the linear horizon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

open Real (exp log)

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A₀ C₀ q : ℝ}
    {a : Arm.Rate} {u : Setting ν b D A₀ C₀ q a}
    {L j n k : ℕ} {M B H c A E K R σ : ℝ}

theorem error (u : Setting ν b D A₀ C₀ q a) (L k : ℕ) (hB : 1 ≤ B) (M : ℝ) :
    ∃ c > (0:ℝ), ∀ j ≥ 1,
      Mark.Error κ k (L*j) (exp (-c*j)) u.H u.cap 0 1 B u.β u.M u.surcharge u.Z
        (exp (-M*j)) := by
  let x := (1+u.β)*u.M*Scalar.entrance κ u.M
  let y := (1+u.β)*u.M*Scalar.price κ u.M
  let z := (1+u.β)*((k:ℝ)+1)*u.surcharge*u.Z
  let f := fun a b => M + overhead L B a b
  let C := max (max (f (x*(1+u.H*u.cap)) (x*(u.H*u.cap)))
    (f (z+y*(1+u.H*u.cap)) (y*(u.H*u.cap)))) (max (f 1 1) (f 1 0))
  refine ⟨max 1 C,one_pos.trans_le (le_max_left ..),fun j hj => ?_⟩
  have h₁ : f (x*(1+u.H*u.cap)) (x*(u.H*u.cap)) ≤ max 1 C :=
    ((le_max_left ..).trans (le_max_left ..)).trans (le_max_right ..)
  have h₂ : f (z+y*(1+u.H*u.cap)) (y*(u.H*u.cap)) ≤ max 1 C :=
    ((le_max_right ..).trans (le_max_left ..)).trans (le_max_right ..)
  have h₃ : f 1 1 ≤ max 1 C :=
    ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have h₄ : f 1 0 ≤ max 1 C :=
    ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  refine ⟨fun n hn => le_trans ?_ (flat hB hn hj h₁),
    fun n hn => le_trans ?_ (flat hB hn hj h₂),le_trans ?_ (flat hB le_rfl hj h₃),
    le_trans ?_ (flat hB le_rfl hj h₄)⟩
  · unfold x Mark.allowance
    exact le_of_eq (by ring)
  · unfold z y Mark.allowance
    exact le_of_eq (by ring)
  · exact le_of_eq (by ring)
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end
