module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Comparison

/-! Read the lower test on the genuine unmarked and marked signals. The first denominator retains the touched cells, and the empty value is the quotient of the two actual vacuum readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset hiding expect
open scoped Classical
open MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Translation (Tilt Positive weight)
open Reflect.Readout (expect)
attribute [local instance 2000] indexDecidable stopDecidable

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m k : ℕ} {L : Experiment.Layout m} {T : Tilt (Word B m)} {t : ℝ}
    {p : Experiment.PricesAt B m L.leaf}
open Critical
open Experiment.Reading (regroup)
variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    (P : Reference.Sensor (Field 2) B) (μ : FieldLaw 2)
    (a : Balance.Track B ρ J b G) (K : Rules B m)
    (hz : ∀ z ∈ L.leaf, (k+1,z) ∈ (L.grow (k+1)).nodes)
local notation "M₀" => L.grow (k+1)

open Network Network.Flow
open Activation
open Activation.Record (Reading TrialSignal trialRead uncharged)
open Activation.Route.Trace (Kernels)
open Shield.Zoom (Columns)
open Translation.Reversal.Normalize (Factored byVacuum)

variable {g : Finset Site → ℂ}
    {κ I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {η θ a₀ b₀ : Wide} {B₁ C₁ K₁ u r : ℝ}
    {q : Columns (Word B m) F u r θ} {z : Z}
    {E : Kernels I Z F u r T.zone η θ B₁ C₁ K₁}
    {R : Reading (Label.State I Z F u r T.zone)}
    {ha : η.val < a₀.val} {hab : a₀.val < b₀.val} {hb : b₀.val < θ.val}

local notation "α₀" => uncharged (b := b₀) T z R t
local notation "D₀" => trialRead T q z E R (ha.trans hab) hb

variable {κ' I' Z' : Type} [Fintype I'] [DecidableEq I'] [Fintype Z']
    {F' : Frame κ'} {η' θ' a' b' : Wide} {B' C' K' u' r' : ℝ}
    {p' : Columns (Word B m) F' u' r' θ'} {z' : Z'}
    {P' : Kernels I' Z' F' u' r' T.zone η' θ' B' C' K'}
    {R' : Reading (Label.State I' Z' F' u' r' T.zone)}
    {ha' : η'.val < a'.val} {hab' : a'.val < b'.val} {hb' : b'.val < θ'.val}

local notation "L₀" => trialRead T p' z' P' R' (ha'.trans hab') hb'


theorem measured_ratio (hl : L.Separate)
    (hm : Marginal L k ρ.kernel (entries ((regroup P m).draw μ) (M₀).leaf)
      (fun z => mixed ρ.kernel K k z.val)
      (entries T.base L.leaf) (fun z => topRule ρ.kernel K z.val))
    (hv : T.zone ⊆ L.leaf) (ht : Positive T t)
    (hp : ∀ i, p.factor i = Precision.Chart.price T t i.val)
    (D : Finset ↥L.leaf) {A : Finset (M₀).Index}
    (f : (↥A → B) → ℝ) (hf : ∀ z, f z ∈ Set.Icc 0 1)
    (h₀ : TrialSignal T q z E R ha hab hb (entries T.base T.zone) T.zone t)
    (h₁ : TrialSignal T p' z' P' R' ha' hab' hb' (trialLaw P μ a hz T hl A f) (retained T D) t)
    (hg : Factored T.zone t α₀ (D₀ T.zone t) g) :
    let b := byVacuum α₀ (L₀ (retained T D) t)
    external P μ ρ.kernel p hz D A f =
      (Translation.Reversal.evaluate (t:ℂ) b T.zone /
        Translation.Reversal.evaluate (t:ℂ) g T.zone).re ∧
    b ∅ = uncharged (b := b') T z' R' t / α₀ ∧ α₀ ≠ 0 := by
  intro b
  refine ⟨(external_ratio P μ a K hz hl hm hv ht hp D f hf).trans
    (congrArg Complex.re (h₀.ratio h₁ ht hg)),?_,h₀.uncharged_ne ht hg⟩
  exact congrArg (· / α₀) (h₁.vacant _ Subset.rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
