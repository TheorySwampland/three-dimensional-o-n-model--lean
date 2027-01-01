module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Gap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An ordinary prediction can be made on the input box itself.
The error relative to any larger box gains the full spatial exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay

open Finset MeasureTheory Reference
open Meet.Reading (positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp)
open Reverse (Test along along_succ along_lift normAt normAt_nonneg normAt_mono normAt_sub)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m M t i j k r n : ℕ} {K : Channel (width m) A} {κ : ℝ} {q : ℕ → Letters A}
    {a b c B C D U : ℝ}

open NonGaussian
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ} {L₀ : ℕ}

theorem space (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ r : ℕ, 2 ≤ r → ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {m M n L₀ : ℕ} {K : Channel (width m) A} {q : ℕ → Letters A} {κ ε : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ) (h : n ≤ M),
      0 < m → ε ≤ η → Temporal.Realized ν hc (q 0) ε L₀ 1 →
      K.push (q 0) = q 1 → 4 ≤ n → ∀ f : Test A n,
        normAt (q 1) r (Reverse.predict hc hκ hq M 0 (Reverse.lift h f) -
          Reverse.lift h (Reverse.predict hc hκ hq n 0 f)) ≤
          C*exp (-(c*n))*normAt (q 0) (2*r) f := by
  obtain ⟨η,hη,C,hC,c,hh,h'⟩ := space_low hν
  refine ⟨η,hη,fun r hr => ⟨C+2,by positivity,c/(2*r),by positivity,?_⟩⟩
  intro A _ _ _ _ m M n L₀ K q κ ε hc hκ hq h hm he hv hs hn f
  have hs' : ∀ j < 1, K.push (q j) = q (j+1) :=
    fun j hj => by rwa [show j = 0 by omega]
  exact Reverse.interpolate hr hC.le (gap hc hκ hq h 1)
    (fun _ hk => gap_norm hc hκ hq hs' h hk)
    (h' hc hκ hq h hm he hv hs' le_rfl (by omega) hn) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
