module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Display

/-! At the physical center identify the bulk density pointwise out to infinity. Only the original graph is localized in the given finite region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt)
open Letter.Period
open Letter.Period.Magnetic.Germ (sample sample_zero)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Selection.Valuation (reduction reduction_surjective constant_reduction)
open Network.Flow.Joint.Density (Actual Reading atPlace)
open scoped Classical Topology

variable {d M : ℕ} {D : Fin d → MvPowerSeries (Fin d) ℝ}
    (hD : ∀ i, MvPowerSeries.constantCoeff (D i) = 0)
    (φ : QuotientRing (Fin d) D M →ₐ[ℝ] RealJet 0)
local notation "π₁" => AlgHom.comp (Subalgebra.val (realForm 0))
  (Separated.evaluate (Nat.zero_le M) φ)

open Filter MeasureTheory Finset
open Network.Volume (Space)
open Acceleration.Support (Carrier Fiber)
open Transfer (Values)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point)
open Transfer.RealArc (column matrix sampled shrink)
open Start.Contact (raw)
variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F G : Frame κ} {T : Tuning κ} {η : Wide} {W : Values}
    {o : F.Tables} {g : G.Tables} {c : ℝ} {S : F.Solvable ι T d o W}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
    {ξ : (Fin d → ℝ) → Table.Map F.Tone} {z : Fin d → Jet ℂ 0}
    {b : Book κ} {L : Mark.Space (Jet ℂ 0) →ₗ[Jet ℂ 0] Jet ℂ 0}
    {P : Module.End (Jet ℂ 0) (κ → Jet ℂ 0)}
    {χ : ℝ → Jet ℂ 0} {I : Flow.Family → Point 2 → Jet ℂ 0}
    (A : Actual S η ξ D M (AlgHom.comp (Subalgebra.val (realForm 0))
      (Separated.evaluate (Nat.zero_le M) φ)) z b L P χ I)
    (v : ℝ → Fin d → ℝ) (hv : ∀ i, top 0 (z i) = v 0 i)
    (hp : G.protect = F.protect)
local notation "R₀" => raw F o η x
local notation "C₀" => column e S v
local notation "D₀" => matrix e S
local notation "T₀" => sampled (shrink S) η x
local notation "H₀" => atPlace η ξ D M (π₁) z S.density

variable {K u r b₀ : ℝ} {X : Finset Site} {w : Flow.Family}
    (h : Ample G T K) (hs : Start.Contact.Setup G T u)
    (hb : Transfer.Bulk.Size G u r b₀) (hw : Carrier G u r X w)
set_option maxHeartbeats 1500000

include hD A hv e

theorem at_place (q : Flow.Sphere) :
    top 0 (H₀ (w,q)) = ∑ i, v 0 i * S.density.form (R₀ 0) (w,q,i) := by
  rw [Joint.Density.atPlace,Joint.Density.row,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Joint.Density.read,at_zero hD φ,hv,Joint.Density.scalar,Joint.Density.chart,
    Joint.Density.sheet,raw,A.base,e.left,mul_comm]

include hp in
theorem local_value {q : Flow.Sphere} (hi : Passage.SiteInput G T K u r X w q) :
    Transfer.localValue G T (R₀ 0) (R₀ 0) (C₀ 0) (D₀ 0) (T₀ 0) w q =
      top 0 (H₀ (w,q)) := by
  rw [at_place hD φ e A v hv]
  exact (Physical.location e S v hp A.ample A.fit A.placement hi).self_of_nhds

include hp h hs hb hw

theorem point {t : Space} (ht : (w,t) ∈ Transfer.Bulk.domain G T) :
    Transfer.Bulk.mass G T b₀ w t *
      Transfer.localValue G T (R₀ 0) (R₀ 0) (C₀ 0) (D₀ 0) (T₀ 0) w
        (Transfer.Bulk.ball G T b₀ w t) = top 0 (I w (WithLp.ofLp t)) := by
  have hi := Transfer.Bulk.site_input h hs hb hw ht
  have he := Physical.site A e.period e.long hp hi
  rw [local_value hD φ e A v hv hp hi,Transfer.Bulk.mass,← smul_eq_mul,← map_smul,he]
  rfl

theorem display (t : Space) :
    Transfer.Bulk.display G T b₀ r Set.univ (R₀ 0) (fun _ => R₀ 0)
      (C₀ 0) (D₀ 0) (T₀ 0) w t =
      if (w,t) ∈ Transfer.Bulk.domain G T then top 0 (I w (WithLp.ofLp t)) else 0 := by
  rw [Transfer.Bulk.display,Set.inter_univ]
  split
  · next ht =>
      rw [Set.indicator_of_mem ht]
      exact point hD φ e A v hv hp h hs hb hw ht
  next ht => rw [Set.indicator_of_notMem ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin
end
