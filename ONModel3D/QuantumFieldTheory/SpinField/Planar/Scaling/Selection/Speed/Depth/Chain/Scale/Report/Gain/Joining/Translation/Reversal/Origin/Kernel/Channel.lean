module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Kernel.Frame

/-! The channel discrepancy varies analytically because every child word is a fixed finite multilinear operation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Kernel

open Finset Network Network.Flow Filter
open Slot (Mass scale)
open Scaling.Selection.Letter.Period.Magnetic
open Scaling.Selection.Letter.Period.Magnetic.Recovery
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Support (Space toSlot)
open Precision.Chart
open scoped Classical Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Frame κ} {u Δ σ : ℝ} {m : ℕ}
    (ℓ : ℕ) (S : Report.Step F u Δ σ m A Θ)
    {K : Reference.Channel (width m) A}
    (hi : Meet.Mixing.Interior K)
    (Y : A → Mass F u)
    {o : F.Tables} {x : Table.Map F.Tone}
    (hv : (scale F ℓ).val/2 < 1/2)
    {W : Flow.Family} (hW : Exterior F ((scale F ℓ).val/2) W)

local notation "r" => Subtype.val (scale F ℓ)

set_option maxHeartbeats 1050000

theorem difference_analytic {Z : ℝ → A → Mass F u}
    (hZ : AnalyticAt ℝ Z 0) (c : A) :
    AnalyticAt ℝ (fun t => difference ℓ S hi (Z t) c) 0 := by
  have he (a : A) : AnalyticAt ℝ (fun t => Z t a) 0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => Mass F u) a).analyticAt _).comp hZ
  unfold difference
  refine AnalyticAt.sub (((Precision.Seed.Shrink.push ℓ S.region.small S.protect S.η).analyticAt _).comp
    (he c)) ?_
  unfold Precision.Lift.push
  refine Finset.analyticAt_fun_sum _ fun w _ =>
    (analyticAt_const (v := (Meet.Terminal.rule hi 0 w).mass c)).smul ?_
  have ht := (Child.layout ℓ S.grading S.region.small (Child.indices m).toEmbedding).analytic_product
    S.η S.protect S.region.small (fun i => he (w (Child.indices m i)))
  exact ((Acceleration.Support.toSingle r).analyticAt _).comp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Kernel
end
