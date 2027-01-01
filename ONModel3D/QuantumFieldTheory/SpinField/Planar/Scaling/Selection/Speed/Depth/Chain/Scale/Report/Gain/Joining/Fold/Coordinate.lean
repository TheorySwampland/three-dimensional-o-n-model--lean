module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Unfold

/-! At a single coordinate use the phase identity after grouping
the insertions by integer period. Only these scalar-coordinate
rows are summed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network Finset
open Chart.Phase (along geometric)
open scoped Topology Ring

variable {V G U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {θ : ℝ} {M : G →L[ℝ] G}

open Chart.Phase (paid total)

theorem coordinate_sum {T : Type*} {Y : T → G →L[ℝ] ℝ} {n : T → ℤ}
    {A D : G →L[ℝ] ℝ} {C : Corrections G → (G →L[ℝ] ℝ)}
    (h : IsUnit (1+M))
    (hp : ∀ k, recover θ k (charges θ (1+M)) = geometric (1+M) k)
    (hA : HasSum Y A) (hD : HasSum (fun i => Chart.Phase.folded (Y i) M (n i)) D)
    (hC : ∀ q, HasSum (fun i => (Y i).comp (recover θ (n i) q)) (C q)) :
    D + (-C (charges θ (1+M))).comp M = A := by
  have hs : HasSum (fun i => paid (Y i) M (n i)) (-C (charges θ (1+M))) := by
    simpa only [paid,hp,Pi.neg_def] using (hC (charges θ (1+M))).neg
  exact total (ContinuousLinearMap.id ℝ ℝ) Y n h hD hA hs


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
