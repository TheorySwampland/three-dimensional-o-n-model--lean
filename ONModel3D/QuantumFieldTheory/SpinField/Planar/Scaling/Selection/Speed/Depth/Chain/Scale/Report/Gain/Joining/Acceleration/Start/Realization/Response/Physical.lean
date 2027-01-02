module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Scale

/-! Sample the actual local integral on a measurable piece. The cube of the chosen radius cancels exactly, including every lower coefficient of the jet. -/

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

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {q : Y → Flow.Sphere} {Ω : Set Y}
local notation "mass₀" => Set.indicator Ω (fun y => (Subtype.val (Prod.snd (q y))^3)⁻¹)

include hγ h₀ hφ hv hz hp A

theorem local_integral (hq : Measurable q) (hΩ : MeasurableSet Ω)
    (hm : Integrable (fun y => mass₀ y * F.diagram.level η (pad w (q y))) ν)
    (hi : ∀ y ∈ Ω, ∃ X : Finset Site, Passage.SiteInput G T K u r X w (q y)) :
    ∃ B : Jet ℂ n, Matches (fun τ => ∫ y, mass₀ y * local₀ τ w (q y) ∂ν) B ∧
      ∀ μ : Module.Dual ℝ (Jet ℂ n), IntegrableOn (fun y => μ (I w (q y).1)) Ω ν ∧
        μ B = ∫ y in Ω, μ (I w (q y).1) ∂ν := by
  obtain ⟨B,hB,h₁⟩ := placed_integral hn hγ h₀ hφ A.analytic A.base hv hz hq S.density
    rfl (m := mass₀) (w := w) hm
  refine ⟨B,hB.congr ?_ rfl,?_⟩
  · filter_upwards [Physical.density e S v hp] with τ hτ
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ Ω
    · exact congrArg (mass₀ y * ·)
        (hτ (w,q y) (Physical.sound A.ample A.fit A.placement e.period e.long hp (hi y hy).choose_spec)).symm
    simp only [Set.indicator_of_notMem hy,zero_mul]
  intro μ
  have hh : (fun y => mass₀ y * μ (place₀ (w,q y))) =
      Ω.indicator (fun y => μ (I w (q y).1)) := by
    funext y
    by_cases hy : y ∈ Ω
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy,
        ← Physical.site A e.period e.long hp (hi y hy).choose_spec,map_smul,smul_eq_mul]
    simp only [Set.indicator_of_notMem hy,zero_mul]
  have hh' := h₁ μ
  rw [hh,integrable_indicator_iff hΩ,integral_indicator hΩ] at hh'
  exact hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
