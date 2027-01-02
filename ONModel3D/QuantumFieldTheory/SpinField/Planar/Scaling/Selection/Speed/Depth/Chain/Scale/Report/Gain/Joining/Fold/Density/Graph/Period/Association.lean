module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Local

/-! Products of time-dependent operator sequences associate on every diagonal. The formal identity is obtained from its zero-error specialization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Finset Meet Selection.Path Selection.Path.Series Network
open Lag.Ordinary
open scoped Topology

variable {X A B C : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ}
    {P : Family ℕ X (Flow.Seq A)} {Q : Family ℕ X (Flow.Seq B)}
    {D : ℕ → Family ℕ X A} {H : ℕ → Family ℕ X B}
    {D' D'' : ℕ → Family ℕ X A} {H' : ℕ → Family ℕ X B}

theorem exact_diagonal {p q : Family ℕ X A}
    (h : Close ⊤ (fun _ => 0) p q) (s n : ℕ) (x : X) :
    p s n (fun _ => x) = q s n (fun _ => x) := by
  obtain ⟨_,_,he⟩ := (h n 1).exists_pos
  obtain ⟨u,hu,t,ht,hut⟩ := eventually_prod_iff.mp he.bound
  refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
  simpa only [pow_one,zero_mul,norm_zero,mul_zero] using
    hut (eventually_top.mp hu s) (eventually_top.mp ht x)

theorem Parallel.assoc {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : ℕ → Family ℕ X (B →L[ℝ] C)}
    {H : ℕ → Family ℕ X (A →L[ℝ] B)}
    {U : ℕ → Family ℕ X (Y →L[ℝ] A)}
    (hw : PositiveScale l w) (hD : Stacked l D) (hH : Stacked l H) (hU : Stacked l U) :
    Parallel l w v (fun i => (D i ⋄ H i) ⋄ U i) (fun i => D i ⋄ H i ⋄ U i) := by
  refine Parallel.local hw ((hD.chain hH).chain hU) (hD.chain (hH.chain hU)) ?_
  exact fun n _ => Eventually.of_forall fun s i _ x =>
    exact_diagonal (Series.chain_assoc (D i) (H i) (U i)) s n x

theorem Parallel.modulo {P' : Family ℕ X (Flow.Seq A)}
    (h : Parallel l w v D D') (hk : k ≠ 0)
    (he : Encodes k D P) (he' : Encodes k D' P') : Modulo l w v P P' := by
  obtain ⟨T,U,hT,hU,_,_,hm⟩ := h k hk
  rwa [unique_encoding hT he,unique_encoding hU he'] at hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
