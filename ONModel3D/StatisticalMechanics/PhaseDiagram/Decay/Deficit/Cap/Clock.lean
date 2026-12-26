module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Record

/-! Projection onto the endpoint of an adapted segment in a finite observation tree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Schatten

variable {W : Type} [Fintype W] {T : Schatten.Tree W} {K : ℕ} {τ : W → ℕ}
  {E : Type} [AddCommGroup E] [Module ℝ E]

/-- A stopping time bounded by the length of the experiment. -/
structure Cut (T : Schatten.Tree W) (K : ℕ) (τ : W → ℕ) : Prop where
  le : ∀ ω, τ ω ≤ K
  agree : ∀ k ω η, T.same k ω η → τ ω ≤ k → τ η = τ ω

theorem Cut.known (h : Cut T K τ) (k : ℕ) : T.Known k fun ω => τ ω = k := by
  intro ω η e
  refine propext ⟨fun hu => ?_,fun hv => ?_⟩
  · exact (h.agree k ω η e hu.le).trans hu
  exact (h.agree k η ω ((T.equiv k).symm e) hv.le).trans hv

theorem Cut.before (h : Cut T K τ) {k : ℕ} {ω η : W} (e : T.same k ω η)
    (hw : k ≤ τ ω) : k ≤ τ η := by
  by_contra! hu
  exact (not_lt.mpr hw) ((h.agree k η ω ((T.equiv k).symm e) hu.le).trans_lt hu)

theorem Cut.strict (h : Cut T K τ) (k : ℕ) : T.Known k fun ω => k < τ ω := by
  intro ω η e
  refine propext ⟨fun hu => ?_,fun hv => ?_⟩
  · by_contra! hn
    exact (not_le.mpr hu) ((h.agree k η ω ((T.equiv k).symm e) hn).trans_le hn)
  by_contra! hn
  exact (not_le.mpr hv) ((h.agree k ω η e hn).trans_le hn)

/-- Projection depends only on the cell containing the given path. -/
theorem local_cond {X Y : W → E} {k : ℕ} {ω : W}
    (h : ∀ η, T.same k ω η → X η = Y η) : T.cond k X ω = T.cond k Y ω := by
  classical
  rw [Tree.cond,Tree.cond]
  exact congrArg (_ • ·) (sum_congr rfl fun η he => congrArg (_ • ·) (h η (mem_filter.mp he).2))

theorem local_const {X : W → E} {x : E} {k : ℕ} {ω : W}
    (h : ∀ η, T.same k ω η → X η = x) : T.cond k X ω = x := by
  rw [local_cond (Y := fun _ => x) h,T.cond_const]

open scoped Classical in
theorem Cut.sum (h : Cut T K τ) {k : ℕ} {ω : W} (hw : k ≤ τ ω) (X : ℕ → W → E) :
    T.cond k (fun η => X (τ η) η) ω =
      ∑ t ∈ Icc k K, T.cond k (fun η => (if τ η = t then (1:ℝ) else 0) • X t η) ω := by
  rw [← congrFun (T.cond_sum (Icc k K) k
    (fun t η => (if τ η = t then (1:ℝ) else 0) • X t η)) ω]
  refine local_cond fun η e => ?_
  rw [sum_eq_single_of_mem (τ η) (mem_Icc.mpr ⟨h.before e hw,h.le η⟩)]
  · simp
  intro t _ hne
  simp [Ne.symm hne]

/-- Optional sampling on a cell where the endpoint has not yet passed. -/
theorem Cut.cond (h : Cut T K τ) {k : ℕ} {ω : W} (hw : k ≤ τ ω) (X : W → E) :
    T.cond k (fun η => T.cond (τ η) X η) ω = T.cond k X ω := by
  classical
  have h₁ := h.sum hw (fun _ => X)
  rw [h.sum hw (fun t => T.cond t X),h₁]
  refine sum_congr rfl fun t ht => ?_
  have he' : T.Known t (fun η => if τ η = t then (1:ℝ) else 0) := by
    intro u v e
    exact ite_congr (h.known t u v e) (fun _ => rfl) (fun _ => rfl)
  rw [← Tree.cond_known_smul he' X,T.cond_cond (mem_Icc.mp ht).1]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
