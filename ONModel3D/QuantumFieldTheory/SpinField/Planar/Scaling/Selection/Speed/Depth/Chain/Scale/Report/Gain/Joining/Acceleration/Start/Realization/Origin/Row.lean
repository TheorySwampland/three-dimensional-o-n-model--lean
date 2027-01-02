module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Charge

/-! A uniform bound on both the point density row and the signed integral over a remote spherical tail, before integration against the original input. -/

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

local notation "J₀" => Joint.Density.result D M (π₁) z η ξ S.motor.away
variable (t : Grade.Gain F o) (hc : t.a * F.cost ≤ G.cost)
    (w : Flow.Family)
set_option maxHeartbeats 1500000

include hD A hv in
theorem at_distance [Nonempty κ] (q : Flow.Sphere) :
    top 0 (J₀ (w,q)) = ∑ i, v 0 i * S.motor.away.form W ((w,q),i) := by
  rw [Joint.Density.result,Joint.Density.row,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Joint.Density.read,at_zero hD φ,hv,Joint.Density.scalar,Joint.Density.chart,
    Joint.Density.sheet,A.base,F.put_slice,S.steady,mul_comm]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
include e hp in
theorem legal {u r : ℝ} {X : Finset Site} (hw : Carrier G u r X w) :
    Legal F.protect F.ratio.val w.2 := by
  simpa only [Frame.ratio,e.period,e.long,hp] using hw.1

include hD e A hv hc

theorem place_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Flow.Family) (q : Flow.Sphere) (a : Wide),
      Legal F.protect F.ratio.val w.2 →
      ‖top 0 (H₀ (w,q))‖ ≤ C * Slot.price G a.val w / Transfer.amount t.a w := by
  have hr : G.ratio.val = F.ratio.val := by simp only [Frame.ratio,e.period,e.long]
  obtain ⟨C,hC,h⟩ := charged hr hc A.fit (t.density S) S.steady
    (fun w q i => (w,q,i)) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (v 0)
  refine ⟨C,hC,fun w q a hw => ?_⟩
  rw [at_place hD φ e A v hv,raw,e.left,F.put_slice,S.steady]
  exact h w q a hw

theorem distance_bound [Nonempty κ] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Flow.Family) (q : Flow.Sphere) (a : Wide),
      Legal F.protect F.ratio.val w.2 →
      ‖top 0 (J₀ (w,q))‖ ≤ C * Slot.price G a.val w / Transfer.amount t.a w := by
  have hr : G.ratio.val = F.ratio.val := by simp only [Frame.ratio,e.period,e.long]
  have hd : t.Lift S.motor.density (Grade.Gain.atPlace F) := t.density S
  obtain ⟨C,hC,h⟩ := charged hr hc A.fit hd.away S.steady
    (fun w q i => ((w,q),i)) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (v 0)
  refine ⟨C,hC,fun w q a hw => ?_⟩
  rw [at_distance hD φ A v hv]
  exact h w q a hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin
end
