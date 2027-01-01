module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Gross

/-! A uniform estimate in the real parameter for every occupied subset of one fixed physical trial. The volume of this chart is allowed to enter the bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)
open Physical.TreeLaw (gross)
open Pairing (exponent)

variable {κ : Type} {F : Frame κ} {η θ a b : Wide} {B : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t L δ δ₀ c₀ : ℝ} {U X : Finset Site}
    (ha : η.val < a.val) (hab : a.val < b.val) (hb : b.val < θ.val)

variable {Ω J V : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype V] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → J → Law V}
    {q : Law (J → V)} {g : (J → V) → ℝ}

theorem trial_price
    (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (h : ∀ a i w f, N.eval _ ((record P).run a i w) (N.pre forget measurable_forget f) =
      N.eval _ (G.record.run a i (forget w)) f)
    (hE : (G.record.tighten ha (hab.trans hb)).Decoupled R c₀ μ Q g)
    (hq : Base μ Q q δ₀) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (hu : U ⊆ Z₀.zone) (hx : X ⊆ Z₀.zone) (ht : Z₀.Disk δ L) (hz : |t| < δ)
    (hc : TrialFee Z₀ b₀ P ha hab hb δ₀ L t) :
    ‖trialRead Z₀ b₀ z P R (ha.trans hab) hb U t X‖ ≤
      gross b (q.mean g) (exponent F a c₀) (charge (B+K) δ₀ a b) t Z₀.zone.card / 4 *
      (2*(δ₀⁻¹*(((record P).tighten (ha.trans hab) hb).majorant
        (exp θ.val*seedCost (∑ i, ‖b₀.column i‖) L)^2)))^X.card := by
  have hf := tracks Z₀ P G h
  have hh : ((record P).tighten ha (hab.trans hb)).Forgets
      (G.record.tighten ha (hab.trans hb)) forget :=
    ⟨hf.measurable,hf.graph,hf.used,hf.run⟩
  have hd := (hh.decoupled hE).front hab hb.le
  have hs := source_narrow b₀ I z Z₀ P hu (ha.trans hab) hb
  have h₀ := inactive Z₀ b₀ z P d (ha.trans hab) hb hu t
  have hp := uniform_price (d.tighten (ha.trans hab) hb) hs measurable_tracked
    (narrower (Route.Trace.closed P) _ _) (narrow_tracked Z₀ P _ _) ht hz
    (sum_nonneg fun i _ => norm_nonneg (b₀.column i)) h₀ X hx
  let x := atoms Z₀ 1 U (spread Z₀ (b₀.source I z Z₀.zone)) t
  let D := (record P).tighten (ha.trans hab) hb
  have hg' (j : ℕ) : D.activation x tracked measurable_tracked X j ∈ grade D.used j := by
    simpa only [Nat.zero_add] using D.activated_grade x tracked measurable_tracked hs.used X j
  refine hd.divided_price hq hg le_rfl hc.forward hg' (sq_nonneg _) hp le_rfl hc.reverse ?_
  intro he j
  rw [card_eq_zero.mp he,h₀,ite_eq_right (Nat.succ_ne_zero _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
