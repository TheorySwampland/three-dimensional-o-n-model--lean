module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Stable

/-! The last step. Segments of a fixed order may be cut differently from those of the
other orders, but the projections active at any one step are orthogonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open scoped Classical

variable {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
  {Λ : Scale V} {τ : ℝ}

variable {site : Fin K → V}

namespace Panel

variable (P : Panel site m J Λ ι)

/-- At a given step a cell is in the selection of at most one active segment. -/
theorem active (k : ℕ) (x : EuclideanSpace ℝ (Cell J K V)) :
    (∑ i, if P.lo i ≤ k ∧ k < P.hi i then ‖P.project i x‖ ^ 2 else 0) ≤ ‖x‖ ^ 2 := by
  rw [← sum_filter]
  simp only [project,Report.norm_trim]
  rw [sum_comm,EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun a _ => ?_
  rw [Real.norm_eq_abs,sq_abs]
  by_cases h : ∃ i, (P.lo i ≤ k ∧ k < P.hi i) ∧ a ∈ P.cells i
  · obtain ⟨i,hi,ha⟩ := h
    rw [sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,hi⟩),ite_eq_left ha]
    intro j hj hne
    refine ite_eq_right fun hb => hne (P.unique j i k ?_ (mem_filter.mp hj).2.1
      (mem_filter.mp hj).2.2 hi.1 hi.2)
    exact (P.rank j _ hb.1).symm.trans (P.rank i _ ha.1)
  · rw [sum_eq_zero (fun i hi => ite_eq_right fun ha => h ⟨i,(mem_filter.mp hi).2,ha⟩)]
    exact sq_nonneg _

end Panel

namespace Column

variable (B : Column S V) (w : Cell J K V → ℝ)

omit [Fintype V] [DecidableEq V] in
theorem later {i : ℕ} (ξ : Record K) (hi : S.time ξ ≤ i) :
    B.path w i ξ = B.path w (S.time ξ) ξ := by
  ext a
  simp only [path,Report.vector,read]
  rw [min_right_comm i,min_right_comm (S.time ξ),min_eq_right hi,min_self]

omit [Fintype V] [DecidableEq V] in
theorem last_step (k : Fin K) (ξ : Record K) :
    B.path w (k.val+1) ξ = B.path w k.val ξ + (B.noise w k ξ + B.trail w k ξ) := by
  rw [B.path_eq w ξ k.isLt,B.path_eq w ξ k.isLt.le,Report.partialSum_step _ k.isLt,
    Report.partialSum_step _ k.isLt]
  abel

omit [DecidableEq V] in
theorem last_drift (k : Fin K) (ξ : Record K) {d : ℝ}
    (hd : ∀ i ≤ K, ‖Report.partialSum (B.trail w) i ξ‖ ≤ d) :
    ‖B.trail w k ξ‖ ≤ 2*d := by
  have h := hd _ k.isLt
  rw [Report.partialSum_step _ k.isLt] at h
  have hs := norm_sub_le
    (Report.partialSum (B.trail w) k.val ξ + B.trail w k ξ)
    (Report.partialSum (B.trail w) k.val ξ)
  rw [add_sub_cancel_left] at hs
  exact hs.trans ((add_le_add h (hd _ k.isLt.le)).trans_eq (by ring))

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
