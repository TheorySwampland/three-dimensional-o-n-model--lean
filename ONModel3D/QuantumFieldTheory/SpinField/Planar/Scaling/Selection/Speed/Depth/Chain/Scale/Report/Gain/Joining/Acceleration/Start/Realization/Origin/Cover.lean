module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Ring
import Mathlib.Tactic.Linarith

/-! The signed integral on each remote sphere and the point density on the adjacent annulus are uniformly bounded after restoring the local price. -/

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
variable (t : Grade.Gain F o) (hc : t.a * F.cost ≤ G.cost)
local notation "J" => Transfer.Bulk.display G T b₀ r Set.univ (R₀ 0) (fun _ => R₀ 0)
    (C₀ 0) (D₀ 0) (T₀ 0)

open Network.Flow.Room (Enclosure)
open Network.Flow.Joint.Density.Annulus (Total)
open Letter.Period.Magnetic.Insertion.Clip (smooth original tail body whole measurable_tail measurable_body)
local notation "J₀" => Joint.Density.result D M (π₁) z η ξ S.motor.away
variable {q : Flow.Sphere}

open Shield.Frontier.Letter.Activation.Record.Far
  (outer cutoff cutoff_pos norm_coordinate outer_measurable)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem radial {q : Flow.Sphere} (h : q.1 = 0) :
    (WithLp.ofLp ⁻¹' tail F T q : Set Space) = outer (cutoff F T q) := by
  ext y
  change (q.2.val*F.period^T.hollow ≤ QFTInfra.Foundation.radius (WithLp.ofLp y - q.1)) ↔
    q.2.val*F.period^T.hollow ≤ ‖y‖
  rw [h,sub_zero,norm_coordinate]

include hD e hp A hv h hs hb hc

theorem cover [Nonempty κ] (ht : ∀ {w : Flow.Family} {q : Flow.Sphere}, Enclosure F w q →
    Total (tail F T q) (I w) (J₀ (w,q))) (X : Finset Site) (a : Wide) :
    ∃ B K' : ℝ, 0 ≤ B ∧ 0 ≤ K' ∧
    ∀ q : Flow.Sphere, q.1 = 0 → ∀ w : Fiber G (r/2) r X,
      Enclosure F w.val q →
      IntegrableOn (J w.val) (outer (cutoff F T q)) ∧
      ‖∫ y in outer (cutoff F T q), J w.val y‖ ≤
        B * Slot.price G a.val w.val / Transfer.amount t.a w.val ∧
      ∀ᵐ y ∂volume.restrict (outer (cutoff F T q)),
        ‖J w.val y‖ ≤ K' * Slot.price G a.val w.val / Transfer.amount t.a w.val * (‖y‖⁻¹)^3 := by
  obtain ⟨B,hB,h₁⟩ := distance_bound hD φ e A v hv t hc
  obtain ⟨K',hK,h₂⟩ := remote_bound (X := X) hD φ e A v hv hp h hs hb t hc
  refine ⟨B,K',hB,hK,fun q hq w hw' => ?_⟩
  have hu : r/2 ≤ u := (le_add_of_nonneg_right
    (mul_pos (Room.of_fit hs.fit).pos hb.positive).le).trans hb.room.le
  have hw := w.property.enlarge hu (Finset.Subset.refl X)
  obtain ⟨hi,he⟩ := exterior hD φ e A v hv hp h hs hb hw hw' (ht hw')
  rw [radial hq] at hi he
  rw [he]
  refine ⟨hi,h₁ w.val q a hw'.proper.legal,?_⟩
  filter_upwards [ae_restrict_mem (outer_measurable (cutoff F T q))] with y hy
  exact h₂ w.val a hw y ((cutoff_pos F T q).trans_le hy)
    (Shield.Frontier.Letter.Activation.Record.Far.clearance T
      (by linarith only [A.fit.protect]) hq hw' hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin
end
