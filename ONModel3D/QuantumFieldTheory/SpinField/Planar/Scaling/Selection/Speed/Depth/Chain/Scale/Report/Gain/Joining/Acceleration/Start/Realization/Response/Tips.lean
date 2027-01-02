module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Touch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Alignment

/-! Each marked cap contributes its tip contacts in the original frame, with the full inside word retained as a multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Letter.Period
open Letter.Period.Magnetic.Germ (sample specialize formal)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Selection.Valuation (reduction)
open Shield.Frontier.Letter.Activation.Record.Arc (coeff expands)
open Network Network.Flow
open Filter MeasureTheory Finset
open scoped Classical Topology

variable {n : ℕ} {f g : ℝ → ℝ} {a b : Jet ℂ n}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {κ : Type} {F : Frame κ} {o : F.Tables} {η : Wide}
    {d M : ℕ} {D : Fin d → MvPowerSeries (Fin d) ℝ}
    (hn : n ≤ M) {φ : QuotientRing (Fin d) D M →ₐ[ℝ] RealJet n}
    {γ : ℝ → Fin d → ℝ}
    (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0) (hφ : Probe.Sampled γ φ)
    {ξ : (Fin d → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ ξ 0) (hb : ξ 0 = F.slice o η.width)
    {v : ℝ → Fin d → ℝ} {z : Fin d → Jet ℂ n}
    (hv : AnalyticAt ℝ v 0) (hz : ∀ i, Probe.jet n (fun τ => v τ i) = z i)
local notation "π₀" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "R₀" => Start.Contact.raw F o η (ξ ∘ γ)
local notation "J₀" => Joint.Density.result D M (π₀) z η ξ
local notation "W₀" => Joint.Density.word D M (π₀) o η ξ
open Transfer (Values)
open Transfer.RealArc (sampled shrink column matrix)
open QFTInfra.Foundation (Point)
open Joint.Density (Actual)
open Acceleration.Support (Carrier Fiber)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {T : Tuning κ} {G : Frame κ} {g₀ : G.Tables} {c : ℝ} {y₀ : ℝ → Table.Map G.Tone}
    {W : Values} {S : F.Solvable ι T d o W}
    (e : Start.Local.Repricing F G c η o g₀ (ξ ∘ γ) y₀)
    (hp : G.protect = F.protect)
    {b₀ : Mark.Book κ} {L : Mark.Space (Jet ℂ n) →ₗ[Jet ℂ n] Jet ℂ n}
    {P : Module.End (Jet ℂ n) (κ → Jet ℂ n)}
    {χ : ℝ → Jet ℂ n} {I : Flow.Family → Point 2 → Jet ℂ n}
    (A : Actual S η ξ D M (AlgHom.comp (Subalgebra.val (realForm n))
      (Separated.evaluate hn φ)) z b₀ L P χ I)
    {K u r b₁ : ℝ} {X : Finset Site} {w : Flow.Family}
    (h : Room.Ample G T K) (hs : Start.Contact.Setup G T u)
    (hw : Carrier G u r X w)
local notation "V₀" => column e S v
local notation "D₀" => matrix e S
local notation "L₀" => sampled (shrink S) η (ξ ∘ γ)
local notation "local₀" => (fun τ => Transfer.localValue G T (R₀ τ) (R₀ τ) (V₀ τ) (D₀ τ) (L₀ τ))
local notation "place₀" => Joint.Density.atPlace η ξ D M (π₀) z S.density
open Origin (align aligned_geometry tips)
open Transfer (Pair)
open Transfer.Shell (Root)
open Transfer.RealArc (lift)
open Seam (inner outer half)
open Start.Passage (edge)
open Seam.Opposite (density domain)
variable [Nonempty κ] {p : Root}
    (hw₁ : Carrier G u r X p.2.2) (hm : IsMark p.2.2 p.2.1)
local notation "turn" => align e.ends
local notation "f₁" => (fun τ a => ∑ i, v τ i * S.motor.touch.form (R₀ τ) (a,i))
local notation "drift₀" => Transfer.RealArc.drift S.motor η (ξ ∘ γ) v
local notation "drift₁" => Joint.Density.row (π₀) z (Joint.Density.read o η ξ D M S.motor.drift)
local notation "H₁" => (fun τ q l => Seam.Actual.halo η (ξ ∘ γ) T q l (V₀)
    (D₀) (L₀) (sampled (Transfer.RealArc.shell S) η (ξ ∘ γ)) o τ p (R₀ τ))
local notation "E₁" => (fun τ q l k => Seam.Actual.endpoint e S v q l k τ p (R₀ τ))
local notation "tips₁" => (fun q τ => ∑ l : Seam.Tip.Leg G q, (H₁ τ q l + ∑ k, E₁ τ q l k))
local notation "tips₂" => (fun (q : Pair F) => ∑ i : Seam.Tip.Leg F q,
  J₀ S.motor.touch (Flow.root (outer F q p)
    (Motor.tip F false (Prod.snd q) i (half F false p))))

include e hp A h hs hw₁ hm

theorem all_tips (q : Pair G) :
    ∀ᶠ τ in 𝓝 (0:ℝ), tips₁ q τ =
      R₀ τ (inner F (turn q) p) * tips F p (turn q) (f₁ τ) := by
  have hc := (Seam.support hs.fit hw₁ hm hs.templates q).2
  obtain ⟨hi,_,_,_,he⟩ := aligned_geometry e.period e.long e.ends T p q
  filter_upwards [touch (r := r) e S v hp h hs A.ample A.fit A.placement] with τ ht
  rw [← hi,← he,tips,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have hh := ht (p := Seam.Tip.location q l p) hc (Seam.Tip.point q l p)
  have hr : Transfer.Shell.root (Seam.Tip.location q l p) =
      Flow.root (outer G q p) (Motor.tip G false q.2 l (half G false p)) := by
    rw [← Seam.Tip.tip]
    rfl
  unfold Seam.Actual.halo Seam.Actual.endpoint
  rw [← mul_sum,← mul_add,hh,hr]

include hγ h₀ hφ hv hz in
theorem tip_jets (q : Pair G) :
    Matches (tips₁ q) (W₀ (inner F (turn q) p) * tips₂ (turn q)) := by
  have ht : Matches (fun τ => tips F p (turn q) (f₁ τ)) (tips₂ (turn q)) :=
    Matches.sum fun i => result hn hγ h₀ hφ A.analytic A.base hv hz S.motor.touch
      (Flow.root (outer F (turn q) p) (Motor.tip F false (turn q).2 i (half F false p)))
  exact ((word hn hγ h₀ hφ A.analytic o η _).mul ht).congr
    ((all_tips hn e hp A h hs hw₁ hm q).mono fun _ h => h.symm) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
