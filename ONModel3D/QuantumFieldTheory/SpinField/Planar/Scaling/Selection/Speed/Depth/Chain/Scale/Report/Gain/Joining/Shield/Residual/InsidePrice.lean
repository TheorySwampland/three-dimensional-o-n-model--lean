module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Report

/-! Attach the actual measurements to each initially retained packet. Even at the origin the comparison uses the unmodified physical denominator. -/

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

variable {κ' I' Z' : Type} [Fintype I'] [DecidableEq I'] [Fintype Z']
    {F' : Frame κ'} {η' θ' a' b' : Wide} {B' C' K' u' r' : ℝ}
    {p' : Columns (Word B m) F' u' r' θ'} {z' : Z'}
    {P' : Kernels I' Z' F' u' r' T.zone η' θ' B' C' K'}
    {R' : Reading (Label.State I' Z' F' u' r' T.zone)}
    {ha' : η'.val < a'.val} {hab' : a'.val < b'.val} {hb' : b'.val < θ'.val}

open Acceleration.Register (Geometry)
open Translation.Reversal (feeAt tariff)
open Translation.Reversal.Direct (Bill Prepared)
open Translation.Packet (capacity)
open Physical.Stationary (mean)
open Physical.Stationary.Measured (Resolved)
open Physical.Window (touching)
open Physical.Ancestor (names)
open Shield.Zoom (lower_band paid_prices)
open Activation.Record (ceiling)

variable {A : Finset (L.grow (k+1)).Index} {l ℓ n d N : ℕ}
    {y H C D ρ₀ δ u₁ r₁ R₀ χ s c b₂ : ℝ} {Y : ℕ → Finset Site}
    {θ₀ : Wide}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6144

open Translation.Packet (grid seedRegister)
open Translation.Attach (starts)
open Shield.Final.Fair (degree payment)
open Shield.Final.Direct (Exact Delivered physical_bill)

variable (hl : L.Separate)
    (hm : Marginal L k ρ.kernel (entries ((regroup P m).draw μ) (L.grow (k+1)).leaf)
      (fun z => mixed ρ.kernel K k z.val)
      (entries T.base L.leaf) (fun z => topRule ρ.kernel K z.val))
    (hv : T.zone ⊆ L.leaf) (ht : Positive T t)
    (hp : ∀ i, p.factor i = Precision.Chart.price T t i.val)
    (f : (↥A → B) → ℝ) (hf : ∀ z, f z ∈ Set.Icc 0 1)
    (h₀ : TrialSignal T q z E R ha hab hb (entries T.base T.zone) T.zone t)
    (h₁ : TrialSignal T p' z' P' R' ha' hab' hb' (trialLaw P μ a hz T hl A f) (retained T (touching hz A)) t)
    (hg : Factored T.zone t (uncharged (b := b₀) T z R t) (trialRead T q z E R (ha.trans hab) hb T.zone t) g)
    (geo : Geometry m H r₁ u₁ δ) (hprep : Prepared m H Y N T t g C D ρ₀ c)
    (hy : 1 ≤ y) (hl₁ : k+2 ≤ l) (hn : (names (L.grow (k+1)) ℓ l A).card ≤ n)
    (hr : 0 ≤ R₀) (hs : y*R₀ ≤ 1) (hb₂ : 2*b₂*|s| ≤ R₀)
    (ht₁ : 2*capacity H*(tariff m H C ρ₀*‖(t:ℂ)‖) ≤ R₀)
    (hy₀ : y ≤ Real.exp (c*N))
    (ho : (t:ℂ) ≠ 0 → (uncharged (b := b₀) T z R t) ≠ 0 →
      let M := (touching hz A).image Subtype.val
      let B := gross θ₀ (mean P μ ρ.kernel A f) χ b₂ s n
      ∀ W ∈ starts (grid T.zone hprep.nonneg) (seedRegister m M) T.zone,
      ∃ J, Exact m H Y t N (M ∪ W) (Translation.Reversal.inserted
          (byVacuum (uncharged (b := b₀) T z R t)
          (trialRead T p' z' P' R' (ha'.trans hab') hb' (retained T (touching hz A)) t)) W) J ∧
        ∀ L, Delivered m H Y N (M ∪ W) L →
          ‖J L‖ ≤ (B/4*ρ₀^W.card) * (‖(t:ℂ)‖^(Shield.Final.Fair.degree L) * Shield.Final.Fair.payment C D L))
include hl hm hv ht hp f hf h₀ h₁ hg geo hprep hy hl₁ hn hr hs hb₂ ht₁ hy₀ ho

theorem inside_price :
    Resolved (external P μ ρ.kernel p hz (touching hz A) A f)
      ((uncharged (b := b') T z' R' t)/(uncharged (b := b₀) T z R t)).re (ceiling θ₀)
      R₀ n (mean P μ ρ.kernel A f) χ y d := by
  refine inside_fair P μ a K hz hl hm hv ht hp f hf h₀ h₁ hg geo hprep hy hl₁ hn hr hs hb₂ ht₁ ?_
  intro ht' hα
  exact physical_bill geo hprep (gross_nonneg (integral_nonneg fun _ =>
    Law.mean_nonneg _ fun i => (hf i).1)) hy₀ ht' (ho ht' hα)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
