module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Tips
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Root
import Mathlib.Tactic.Ring

/-! Combine both halves of a marked seam, including the link derivative and the signed unit correction, in the stationary jet algebra. -/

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

include e hγ h₀ hφ hv hz A hp h hs hw₁ hm

theorem outside (q : Pair G) :
    Matches (fun τ => Seam.Actual.outside e S v q τ p (R₀ τ))
      (W₀ (inner F (turn q) p) * J₀ (S.motor.side false (turn q).2) (half F false p)) := by
  obtain ⟨_,_,_,hn',_⟩ := aligned_geometry e.period e.long e.ends T p q
  have h₁ := opposite_window hn hγ h₀ hφ hv hz e hp A h hs hw₁ hm q
  have h₂ := ((constant hn hγ h₀ hφ ((Motor.word G false q.2).size:ℝ)).mul
    (drift hn hγ h₀ hφ hv hz e A)).mul (fixed hn hγ h₀ hφ e A q p)
  have h₃ := tip_jets hn hγ h₀ hφ hv hz e hp A h hs hw₁ hm q
  refine ((h₁.add h₂).add h₃).congr .rfl ?_
  have hu := (proper e hp hw₁).half A.fit hm (0 : Fin 1) false
  rw [Joint.Density.side D M _ _ S.motor A.analytic A.base A.ample A.fit A.placement
    false (turn q).2 (half F false p) hu,ite_eq_right (by decide : ¬false = true),
    zero_smul,zero_add,hn']
  simp only [Algebra.smul_def,map_neg,outer]
  ring

theorem seam :
    Matches (fun τ => Seam.Actual.all e S v τ p (R₀ τ))
      (J₀ (Joint.Density.seamAt S.motor p.2.1) p.2.2) := by
  have hu := proper e hp hw₁
  rw [Joint.Density.seam D M _ _ S.motor A.analytic A.base A.ample A.fit _ hu hm,
    ← Equiv.sum_comp (turn)]
  refine Matches.sum fun q => ?_
  have h₁ := (outside hn hγ h₀ hφ hv hz e hp A h hs hw₁ hm q).add
    (inside hn hγ h₀ hφ hv hz e A q p)
  have h₂ := negative hn hγ h₀ hφ (matrix_jet hn hγ h₀ hφ e A q)
  have h₃ := (link hn hγ h₀ hφ hv hz e A q).mul (fixed hn hγ h₀ hφ e A q p)
  refine ((h₂.mul h₁).add h₃).congr .rfl ?_
  simp only [Seam.inner,Seam.outer,half,Seam.index,Joint.Density.wing,Motor.half,Motor.seam]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
