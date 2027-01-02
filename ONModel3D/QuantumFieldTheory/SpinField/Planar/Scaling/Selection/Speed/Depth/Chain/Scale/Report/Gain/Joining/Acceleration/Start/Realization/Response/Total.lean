module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Annulus

/-! Subtract the finite observation from the complete signed density. The exterior retains the point-hole indicator until the support is enclosed. -/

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

open Network.Volume (Space)
open Network.Flow.Joint.Density.Annulus (Total)
open Letter.Period.Magnetic.Insertion.Clip (smooth original)
open QFTInfra.Foundation (Point)
open Transfer.Bulk (domain measurable_domain)
open Start.Local (region region_measurable)
variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {w : Flow.Family} {r : ℝ} (X : Finset Site)
    {I : Point 2 → Jet ℂ n} {B V : Jet ℂ n}

def masked (G : Frame κ) (T : Tuning κ) (w : Flow.Family) (f : Point 2 → ℝ) : Space → ℝ :=
  (Prod.mk w ⁻¹' domain G T).indicator (fun z => f (WithLp.ofLp z))

theorem total (hp : G.period = F.period)
    (ht : Total (smooth F T (original w).unit Set.univ) I V)
    (μ : Module.Dual ℝ (Jet ℂ n)) :
    Integrable (masked G T w (fun y => μ (I y))) ∧
      μ V = ∫ z, masked G T w (fun y => μ (I y)) z := by
  obtain ⟨hi,he⟩ := ht μ
  obtain ⟨hi',he'⟩ := Origin.transfer_integral _ hi
  have hs : MeasurableSet (Prod.mk w ⁻¹' domain G T) :=
    measurable_prodMk_left (measurable_domain G T)
  have hh : Prod.mk w ⁻¹' domain G T =
      (WithLp.ofLp ⁻¹' smooth F T (original w).unit Set.univ : Set Space) :=
    Set.ext fun _ => Origin.zone hp
  rw [masked,integrable_indicator_iff hs,integral_indicator hs,hh]
  exact ⟨hi',he.trans he'.symm⟩

theorem subtract (hp : G.period = F.period)
    (ht : Total (smooth F T (original w).unit Set.univ) I V)
    (hb : ∀ μ : Module.Dual ℝ (Jet ℂ n),
      μ B = ∫ z in Start.Local.region r X, masked G T w (fun y => μ (I y)) z)
    (μ : Module.Dual ℝ (Jet ℂ n)) :
    μ B - μ V = -(∫ z in (Start.Local.region r X)ᶜ, masked G T w (fun y => μ (I y)) z) := by
  obtain ⟨hi,he⟩ := total hp ht μ
  rw [hb μ,he,← integral_add_compl (region_measurable r X) hi,sub_add_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
