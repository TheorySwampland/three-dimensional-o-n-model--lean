module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Range

/-! The full density level is integrable against the local insertion mass on bounded windows with positive minimum scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt Proper)
open Filter MeasureTheory Finset
open Acceleration.Support (Carrier Fiber)
open Transfer (Values)
open Transfer.RealArc (column matrix sampled shrink)
open QFTInfra.Foundation (Point)
open Start.Contact (raw)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η : Wide}
    {o : F.Tables} {g : G.Tables} {c : ℝ} {d : ℕ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QFTInfra.Foundation (Point)
open QFTInfra.Foundation (radius)
open Network.Flow.Room (count_pad)
open Network.Volume (unitVolume)
open Real (exp)
variable {L H : ℝ}

theorem level_bound (F : Frame κ) (η : Wide) (w : Flow.Family) (hL : 0 < L) (H : ℝ) :
    ∃ C : ℝ, ∀ q : Flow.Sphere, QFTInfra.Foundation.radius q.1 ≤ H → L ≤ q.2.val →
      q.2.val ≤ H → F.diagram.level η (pad w q) ≤ C := by
  obtain ⟨l,R,hl,hR,hu⟩ := pad_bound F w hL H
  let S := 1 + ((w.1+1:ℕ):ℝ) + count w.2 + gapRate F.ratio.val *
    (unitVolume * Real.log ((R+R)/R) +
       2 * (((w.1+1:ℕ):ℝ) * (unitVolume * (Real.log ((l/R)⁻¹) + 3))))
  refine ⟨F.cost^(w.1+1) * markPrice F.ratio.val^(count w.2) * exp (η.val*S),?_⟩
  intro q hq hs hs'
  have hp : expense F.ratio.val (pad w q).2 ≤ S := by
    have hh := expense_bound F (pad w q).2 hl hR (hu q hq hs hs')
    rw [Room.count_pad,Fintype.card_fin] at hh
    exact hh
  change F.cost^(pad w q).1 * markPrice F.ratio.val^(count (pad w q).2) *
    exp (η.val*expense F.ratio.val (pad w q).2) ≤ _
  rw [count_pad]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp η.nonneg))
    (mul_nonneg (pow_nonneg F.cost_pos.le _) (pow_nonneg (markPrice_pos F.ratio.property).le _))

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {f : Y → Flow.Sphere} {m : Y → ℝ}

theorem level_integrable (F : Frame κ) (η : Wide) (w : Flow.Family)
    (hf : Measurable f) (hm : Integrable m ν) (hL : 0 < L)
    (hh : ∀ᵐ y ∂ν, m y ≠ 0 → QFTInfra.Foundation.radius (f y).1 ≤ H ∧ L ≤ (f y).2.val ∧ (f y).2.val ≤ H) :
    Integrable (fun y => m y * F.diagram.level η (pad w (f y))) ν := by
  obtain ⟨C,hC⟩ := level_bound F η w hL H
  have hs : Measurable (fun y => F.diagram.level η (pad w (f y))) :=
    F.diagram.measurable_level.comp
      (measurable_const.prodMk (measurable_pad.comp (measurable_const.prodMk hf)))
  refine (hm.abs.mul_const |C|).mono'
    (hm.aestronglyMeasurable.mul hs.aestronglyMeasurable) ?_
  filter_upwards [hh] with y hy
  by_cases h : m y = 0
  · simp only [h,zero_mul,norm_zero,abs_zero,le_refl]
  obtain ⟨hq,ha,hb⟩ := hy h
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (F.diagram.level_pos ..).le]
  exact mul_le_mul_of_nonneg_left ((hC _ hq ha hb).trans (le_abs_self _)) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
