module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Column

/-! Evaluate the two endpoint weights of the actual expansion using the same lifted vector and inverse Gram operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel

open Filter Finset Network Network.Flow Acceleration
open Start.Transfer.RealArc (lift sampled atoms dual column matrix_form column_form)
open Start.Local (Repricing amplitude amplitude_apply)
open Mark.Group.Band (Covariant)
open scoped Classical Topology

variable {κ ι : Type} {F G : Frame κ}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {o : F.Tables} {g : G.Tables} {T : Tuning κ}
    {c : ℝ} {η : Wide} {W : Family → ℝ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Repricing F G c η o g x y) (s : F.Solvable ι T r o W)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem ends (he : G.ends = F.ends) (i : Fin G.ends.count) (j : κ) :
    F.ends.right j (lift he i) = G.ends.right j i ∧
    F.ends.left j (lift he i) = G.ends.left j i := by
  cases F
  cases G
  dsimp only at he
  subst_vars
  exact ⟨rfl,rfl⟩

theorem matrix_at :
    ∀ᶠ t in 𝓝 (0:ℝ), Start.Transfer.RealArc.matrix e s t =
      matrix G (Joint.Change.dual s η (x t)) := by
  filter_upwards [matrix_form e s,Start.Transfer.RealArc.sampled_form e s.twin rfl] with t hm hd
  let R := Start.Contact.raw F o η x t
  refine funext fun i => (hm i).trans ?_
  change (∑ k, (∑ j, s.twin.form R (j,k) * F.ends.right j (lift e.ends i.2)) *
    F.ends.left k (lift e.ends i.1)) = _
  unfold matrix
  refine sum_congr rfl fun k _ => congrArg₂ (· * ·) ?_ (ends e.ends i.1 k).2
  refine sum_congr rfl fun j _ => congrArg₂ (· * ·) ?_ (ends e.ends i.2 j).1
  change _ = entry j k (Joint.Change.dual s η (x t))
  rw [Joint.Change.dual,entry_matrix]
  exact (hd (j,k)).symm

theorem column_at {Q : (ι → ℝ) →L[ℝ] κ → ℝ} (hQ : s.spread = Frame.array Q)
    (v : ℝ → Fin r → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), column e s v t =
      amplitude G (Joint.Change.lift s η Q (x t) (v t)) := by
  have ht := e.first.continuousAt.tendsto
  rw [e.left] at ht
  filter_upwards [column_form e s v,ht.eventually (Joint.Density.charge_form η hQ)]
    with t hm hc
  refine funext fun i => (hm i).trans ?_
  let L := Joint.Change.lift s η Q (x t)
  let B := ((amplitude G).comp L).toLinearMap
  let P := (LinearMap.proj i : (Fin G.ends.count → ℝ) →ₗ[ℝ] ℝ)
  have hv := Mark.apply_vector (P.comp B) (v t)
  refine Eq.trans ?_ hv.symm
  refine sum_congr rfl fun j _ => ?_
  simp only [P,B,smul_eq_mul,LinearMap.comp_apply,LinearMap.proj_apply,
    ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply]
  rw [amplitude_apply]
  refine congrArg (v t j * ·) ((hc (lift e.ends i) j).trans ?_)
  refine sum_congr rfl fun k _ => congrArg₂ (· * ·) ?_ (ends e.ends i k).1
  refine congrArg (fun w => L w k) ?_
  funext n
  by_cases hn : n = j <;> simp [hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel
end
