module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.State

/-! Pointwise continuous bilinear products preserve the signed state, including the uniform convergence of its constant matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Lag
open Lag.Ordinary (Encodes Light)
open Period (Stacked Parallel)
open Resolve (Both branch pair pair_bound)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {X E V F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k C : ℕ}
    {D H : ℤ → Family ℕ X E} {p : Family ℕ X E}

variable {o : E} {z : V} {q : Family ℕ X V} {D' : ℤ → Family ℕ X V}

theorem product_origin (M : E →L[ℝ] V →L[ℝ] F)
    (p : Family ℕ X E) (q : Family ℕ X V) (s : ℕ) :
    origin (Series.product M p q s) = M (origin (p s)) (origin (q s)) := by
  rw [origin,Series.diag,Nat.zero_add,sum_range_one,Nat.sub_zero]
  rfl

theorem State.product (h : State l w v D p o) (M : E →L[ℝ] V →L[ℝ] F)
    (h' : State l w v D' q z) :
    State l w v (fun i => Series.product M (D i) (D' i)) (Series.product M p q) (M o z) := by
  have hc : Continuous (fun t : E × V => M t.1 t.2) :=
    (M.continuous.comp continuous_fst).clm_apply continuous_snd
  refine ⟨h.paired.product M h'.paired,?_,?_,?_,Series.bounded M h.bounded h'.bounded⟩
  · intro s
    obtain ⟨m,hm⟩ := h.tail s
    obtain ⟨n,hn⟩ := h'.tail s
    refine ⟨max m n,fun j hj => ?_⟩
    funext k
    simp only [Series.product,hm j (le_trans (le_max_left ..) hj),hn j (le_trans (le_max_right ..) hj)]
  · simp only [product_origin]
    exact (hc.tendsto (o,z)).comp (h.limit.prodMk_nhds h'.limit)
  simp only [product_origin]
  exact (hc.tendsto (o,z)).comp (h.base.prodMk_nhds h'.base)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
