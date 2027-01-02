module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Drift
import Mathlib.Tactic.Ring

/-! The sum of the actual correction series, point contacts, and drift is exactly the nonintegral part of the root answer on the whole stationary jet. -/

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
open Transfer.Shell (Root)
open Transfer.RealArc (shell Stage)
open Start.Contact (Key exterior)
open Joint.Density (tipAt pointSet indexed)
variable [Nonempty κ] (w₁ : Fiber G u r X) (a₁ : Wide)
local notation "O" => (fun τ => Transfer.Shell.raw G T (R₀ τ) (R₀ τ) (V₀ τ) (D₀ τ) (L₀ τ)
  (sampled (shell S) η (ξ ∘ γ) τ))
local notation "R₂" => (fun m => (a₁,m,w₁.val))
local notation "P₀" => (fun τ (k : Key G d) =>
  exterior S.motor (R₀ τ) (fun _ => R₀ τ) (v τ) (Start.Contact.move e.ends (Prod.fst k)) (Prod.snd k)
    (fun m => Transfer.Shell.mark m w₁) w₁.val)
local notation "drift₀" => Transfer.RealArc.drift S.motor η (ξ ∘ γ) v
local notation "drift₁" => Joint.Density.row (π₀) z (Joint.Density.read o η ξ D M S.motor.drift)
local notation "contact₀" => (fun τ =>
  (∑ k : Key G d, P₀ τ k) + drift₀ τ * Transfer.Drift.read w₁ (fun _ => R₀ τ) +
    ∑ m ∈ range (Sigma.fst (Subtype.val w₁)), ite (IsPoint w₁.val m) (O τ (R₂ m)) 0)

include e hγ h₀ hφ hv hz A

theorem drift :
    Matches (drift₀) (-drift₁) := by
  have hh := direction hn hγ h₀ hφ hv hz (fun i =>
    Joint.Density.analytic o η A.analytic A.base S.motor.drift i)
  exact (negative hn hγ h₀ hφ hh).congr ((Transfer.RealArc.drift_form e S.motor v).mono fun _ h => h.symm) rfl

include hp h hs in
theorem contacts (q : Flow.Sphere) :
    Matches (contact₀)
      (J₀ S.motor.answer (w₁.val,q) -
        (J₀ S.motor.bulk (w₁.val,q) + J₀ S.motor.away (w₁.val,q))) := by
  have hc := Matches.sum (fun i : pointSet w₁.val =>
    result hn hγ h₀ hφ A.analytic A.base hv hz S.motor.touch (tipAt w₁.val i.val))
  have hd := (drift hn hγ h₀ hφ hv hz e A).mul ((constant hn hγ h₀ hφ (pointCount w₁.val:ℝ)).mul
    (word hn hγ h₀ hφ A.analytic o η w₁.val))
  refine (hc.add hd).congr ?_ ?_
  · filter_upwards [touches e S v hp h hs A.ample A.fit A.placement w₁ a₁] with τ hτ
    rw [Transfer.Drift.read_const,← hτ,add_right_comm]
  have hw' := proper e hp w₁.property
  rw [Joint.Density.answer D M _ _ S.motor A.analytic A.base A.ample,
    Joint.Density.raw D M _ _ S.motor A.analytic A.base A.ample,
    Joint.Density.touches D M _ _ S.motor A.analytic A.base A.ample A.fit _ hw']
  simp only [Algebra.smul_def,map_neg]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
