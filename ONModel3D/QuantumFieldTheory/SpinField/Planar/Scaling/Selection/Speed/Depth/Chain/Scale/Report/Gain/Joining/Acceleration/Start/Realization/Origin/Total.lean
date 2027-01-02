module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Bulk

/-! Carry the signed tail and the full bulk integral of the actual field to the scalar at the Euclidean center. -/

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

open Network.Flow.Room (Proper Avoids around_power clearance_lt reduction reduction_pos)
local notation "J" => Transfer.Bulk.display G T b₀ r Set.univ (R₀ 0) (fun _ => R₀ 0)
    (C₀ 0) (D₀ 0) (T₀ 0)

open Network.Flow.Room (Enclosure)
open Network.Flow.Joint.Density.Annulus (Total)
open Letter.Period.Magnetic.Insertion.Clip (smooth original tail body whole measurable_tail measurable_body)
local notation "J₀" => Joint.Density.result D M (π₁) z η ξ S.motor.away
local notation "E₀" => smooth F T (Letter.Period.Magnetic.Insertion.Clip.Pins.unit (original w)) Set.univ
variable {q : Flow.Sphere}

include hD e hp A hv h hs hb hw

theorem exterior [Nonempty κ] (hq : Enclosure F w q) (ht : Total (tail F T q) (I w) (J₀ (w,q))) :
    IntegrableOn (J w) (WithLp.ofLp ⁻¹' tail F T q) ∧
    (∫ y in WithLp.ofLp ⁻¹' tail F T q, J w y) = top 0 (J₀ (w,q)) := by
  obtain ⟨hi,he⟩ := ht (top 0)
  obtain ⟨hi',he'⟩ := transfer_integral _ hi
  have hm := (measurable_tail F T q).preimage (PiLp.volume_preserving_ofLp (Fin 3)).measurable
  have hj : Set.EqOn (J w) (fun y : Space => top 0 (I w (WithLp.ofLp y)))
      (WithLp.ofLp ⁻¹' tail F T q) := by
    intro y hy
    rw [display hD φ e A v hv hp h hs hb hw,ite_eq_left (within_tail e.period A.fit hq hy)]
  exact ⟨(integrableOn_congr_fun hj hm).mpr hi',
    (setIntegral_congr_fun hm hj).trans (he'.trans he.symm)⟩

theorem entire (hq : Enclosure F w q) {V : Jet ℂ 0}
    (ht : Total (E₀) (I w) V) :
    Integrable (J w) ∧ (∫ y, J w y) = top 0 V := by
  obtain ⟨hi,he⟩ := ht (top 0)
  obtain ⟨hi',he'⟩ := transfer_integral _ hi
  have hm : MeasurableSet (E₀) := by
    rw [whole T A.fit hq]
    exact (measurable_body ..).union (measurable_tail ..)
  have hm' := hm.preimage (PiLp.volume_preserving_ofLp (Fin 3)).measurable
  have hj : J w = (WithLp.ofLp ⁻¹' (E₀) : Set Space).indicator
      (fun y => top 0 (I w (WithLp.ofLp y))) := by
    funext y
    rw [display hD φ e A v hv hp h hs hb hw,zone e.period]
    by_cases hy : WithLp.ofLp y ∈ E₀
    · rw [ite_eq_left hy,Set.indicator_of_mem (Set.mem_preimage.mpr hy)]
    rw [ite_eq_right hy,Set.indicator_of_notMem (fun h => hy (Set.mem_preimage.mp h))]
  rw [hj,integral_indicator hm']
  exact ⟨(integrable_indicator_iff hm').mpr hi',he'.trans he.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin
end
