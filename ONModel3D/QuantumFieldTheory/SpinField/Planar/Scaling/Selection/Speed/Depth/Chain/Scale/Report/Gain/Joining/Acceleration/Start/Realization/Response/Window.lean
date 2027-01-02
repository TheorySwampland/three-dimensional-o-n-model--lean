module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Body
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Reading

/-! Identify the full opposite-cap jet in the original arm frame, using the physical edge unit on the measured side. -/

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

open Letter.Period.Magnetic.Insertion.Weak (unscale)
local notation "cup" => (fun τ q => Seam.Opposite.response G T q
  (R₀ τ) (R₀ τ) (V₀ τ) (D₀ τ) (L₀ τ) p)

include hγ h₀ hφ hv hz hp A h hs hw₁ hm

theorem opposite_window (q : Pair G) :
    Matches (fun τ => cup τ q)
      (W₀ (inner F (turn q) p) * J₀ (Joint.Density.cap S.motor false (turn q).2) (half F false p)) := by
  let R := Prod.mk p ⁻¹' domain G T q
  let f := edge G T (Seam.sphere G p)
  have hR : MeasurableSet R := measurable_prodMk_left (Seam.Opposite.measurable_domain G T q)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  obtain ⟨B,hB,h₁⟩ := local_integral hn hγ h₀ hφ hv hz e hp A
    (ν := volume) (K := K) (u := u) (r := r) (w := outer G q p) hf hR
    (edge_level F T η p q)
    (fun y hy => ⟨X,Seam.Opposite.input h hs hw₁ hm hy⟩)
  have hu := (proper e hp hw₁).half A.fit hm (0 : Fin 1) false
  have hc := unscale (Joint.Density.window D M (π₀) z S.motor A.analytic A.base
    A.sound A.vacuum A.ample A.fit A.placement hu (turn q).2)
  obtain ⟨hi,ho,hd,_,_⟩ := aligned_geometry e.period e.long e.ends T p q
  have hh : B = J₀ (Joint.Density.cap S.motor false (turn q).2) (half F false p) := by
    apply Module.eval_apply_injective ℝ
    apply LinearMap.ext
    intro μ
    refine (h₁ μ).2.trans ?_
    unfold R
    rw [ho,hd]
    exact (hc μ).2.symm
  refine ((word hn hγ h₀ hφ A.analytic o η (inner G q p)).mul hB).congr .rfl ?_
  rw [hi,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
