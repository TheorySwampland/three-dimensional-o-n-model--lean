module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Initial.Graph

/-! Extract the generated first-order empty-support term, allowing a nontrivial value for the marked measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)
open UniqueCFT.Report (Law)
open Translation.Interior

variable {κ : Type} {F : Frame κ} {η θ a b : Wide} {B : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t L δ δ₀ c₀ : ℝ} {U X : Finset Site}
    (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (ha : η.val < a.val) (hab : a.val < b.val) (hb : b.val < θ.val)
    {Ω J V : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype V] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → J → Law V}
    {q : Law (J → V)} {g : (J → V) → ℝ}
    (h : ∀ a i w f, N.eval _ ((record P).run a i w) (N.pre forget measurable_forget f) =
      N.eval _ (G.record.run a i (forget w)) f)
    (hE : (G.record.tighten ha (hab.trans hb)).Decoupled R c₀ μ Q g)
    (hq : Base μ Q q δ₀) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    {l : Filter ℝ} (hℓ : l ≤ 𝓝[≠] 0) (ht : Z₀.Disk δ L)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

include d hE hq hg hℓ in
theorem vacant_response (hU : U ⊆ Z₀.zone) :
    Tendsto (fun t : ℝ => (trialRead Z₀ b₀ z P R (ha.trans hab) hb U t ∅ - (q.mean g:ℂ))/t)
      l (𝓝 (N.eval _ (vacuum b (Route.Body.initial I z F u r Z₀.zone)) (R b 1) : ℂ)) := by
  let w := Route.Body.initial I z F u r Z₀.zone
  let D := (G.record.tighten ha (hab.trans hb)).portion le_rfl hab hb.le
  have hd : D.Decoupled R c₀ μ Q g := hE.front hab hb.le
  have hw : D.used w = 0 := (G.vacant z).1
  have he := hd.origin hq hw (G.vacant z).2
  have hh := Leading.response hd hq hg (vacuum_mem hw)
  refine (Leading.slope hℓ hh).congr (fun t => ?_)
  rw [trial_vacuum Z₀ b₀ z P R d (ha.trans hab) hb hU t,continuation_real]
  have h₀ : continuation R b (vacuum b w) 0 = (q.mean g:ℂ) := by
    rw [← Complex.ofReal_zero,continuation_real,zero_value,he]
  rw [h₀]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
