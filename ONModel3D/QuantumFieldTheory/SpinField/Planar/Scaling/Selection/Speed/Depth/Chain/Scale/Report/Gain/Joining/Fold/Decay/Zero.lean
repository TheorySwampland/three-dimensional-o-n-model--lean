module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Step
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The constant coefficient of the weighted step has exactly the
ordinary posterior action, so there is no forcing at the lowest degree. -/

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

open PowerSeries WordJet WordJet.Refine WordJet.Shield
open Meet.Taylor (table)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment attach)
open Marginal.Correction (stack reciprocal)
variable {d e s : ℕ} {F : Word A M → Direction} {p : Letters A}
  {hp : ∀ S x, 0 < entries p S x}

open Recovery.Layer.Band.Tree (combine le_combine extract)
variable [Nonempty A] (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
  (hq : ∀ j, Lower (q j) κ)
  {W : Word A (combine M m) → Direction} {G : ℕ → Word A M → Direction}
  {mode : Bool} {J : ℕ}

theorem step_zero (hw : ∀ x, constantCoeff (W x) = 1) (j : ℕ) (f : Word A M → Direction) :
    layer (move hc hκ hq j W f - plain hc hκ hq j f) 0 = 0 := by
  let T := Meet.Terminal.support hc M
  let P := law hκ hq j (combine M m)
  let J := attach P (Meet.Taylor.kernel T)
  let g := f ∘ extract (le_combine M m)
  have he : ∀ z : Word A (combine M m) × Word A M, constantCoeff ((W ∘ Prod.fst) z) = 1 :=
    fun z => hw z.1
  funext y
  let x : Word A (combine M m) := Classical.choice inferInstance
  change coeff 0 (((reverseStep P (Meet.Taylor.kernel T) W g -
    ordinary P (Meet.Taylor.kernel T) g) ∘ Prod.snd) (x,y)) = 0
  rw [remainder_shift _ _ hw g 0,coeff_zero_eq_constantCoeff_apply]
  exact remainder_constant J Prod.snd he _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
