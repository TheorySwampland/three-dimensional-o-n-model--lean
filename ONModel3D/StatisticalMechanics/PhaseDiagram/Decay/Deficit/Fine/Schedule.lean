module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Protect

/-! Each protected slot has its own time of release. A zero time denotes
a slot already expanded in absolute value, slow/fine.md (6)–(8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset MeasureTheory Cumulant Cumulant.Model

variable {ι Ω : Type} [DecidableEq ι] {x z : ι → Site} {H : Finset ι} {l : ℕ}
  {P : Param} {s : State ι} {f g : ι} {C : Finset (Option ι)}

theorem close_shifted (hP : P.Fits) (hc : ∀ i ∈ H, Clear x z (P.gap l) i)
    (c : Close (frame P x ∅) l s C f g) :
    f ∉ H ∧ g ∉ H ∧ ∀ U ⊆ H, Close (frame P (shifted x z U) ∅) l s C f g := by
  have hf : f ∉ H := fun h => (hc f h).far hP le_rfl c.ne.symm c.near
  have hg : g ∉ H := by
    intro h
    refine (hc g h).far hP le_rfl c.ne fun a => ?_
    rw [Int.cast_sub, abs_sub_comm, ← Int.cast_sub]
    exact c.near a
  refine ⟨hf, hg, fun U hU => ⟨c.mem,c.left,c.right,c.ne,trivial,?_,c.time⟩⟩
  simpa only [frame, shifted, ite_eq_right (notMem_mono hU hf), ite_eq_right (notMem_mono hU hg)]
    using c.near

variable [Fintype ι] {τ : ι → ℕ}

/-- Pending differences after `t` layers. -/
def pending (τ : ι → ℕ) (t : ℕ) : Finset ι := univ.filter (fun i => t < τ i)

omit [DecidableEq ι] in
theorem mem_pending {i : ι} : i ∈ pending τ l ↔ l < τ i := by simp [pending]

omit [DecidableEq ι] in
theorem pending_anti (τ : ι → ℕ) : Antitone (pending τ) := fun _ _ h _ hi =>
  mem_pending.mpr (h.trans_lt (mem_pending.mp hi))

theorem mem_release {i : ι} : i ∈ pending τ l \ pending τ (l+1) ↔ τ i = l+1 := by
  rw [mem_sdiff, mem_pending, mem_pending]
  omega

/-- Only the shifts already joined are charged in the current product. -/
def budget (τ : ι → ℕ) (a : ι → ℝ) (A : ℝ) (t : ℕ) : ℝ :=
  (∏ i ∈ pending τ 0 \ pending τ t, a i) * A

theorem budget_zero (τ : ι → ℕ) (a : ι → ℝ) (A : ℝ) : budget τ a A 0 = A := by simp [budget]

theorem budget_succ (τ : ι → ℕ) (a : ι → ℝ) (A : ℝ) (t : ℕ) :
    budget τ a A (t+1) = (∏ i ∈ pending τ t \ pending τ (t+1), a i) * budget τ a A t := by
  have h : pending τ 0 \ pending τ t ⊆ pending τ 0 \ pending τ (t+1) :=
    sdiff_subset_sdiff (Subset.refl _) (pending_anti τ (Nat.le_succ t))
  have e : (pending τ 0 \ pending τ (t+1)) \ (pending τ 0 \ pending τ t) =
      pending τ t \ pending τ (t+1) := by
    ext i
    simp only [mem_sdiff, mem_pending]
    omega
  rw [budget, budget, ← mul_assoc, ← e, prod_sdiff h]

variable [MeasurableSpace Ω] {μ : Measure Ω} {W : Choice ι Ω μ} {D : Finset (Finset (Option ι))}
  {a : ι → ℝ} {A : ℝ}

theorem run (hP : P.Fits) (hD : Family D) (hcover : ∀ i, ∃ C ∈ D, some i ∈ C)
    (hb : W.base.frame = frame P x ∅) (hf : ∀ U, W.frame U = frame P (shifted x z U) ∅)
    (hl : W.base.last = P.J) (hg : ∀ U, (W.view U).Good) (ht : ∀ i, τ i ≤ P.J)
    (hc : ∀ t, ∀ i ∈ pending τ t, Clear x z (P.gap (t+1)) i)
    (ha : ∀ i, 0 < τ i → 0 ≤ a i) (hA : 0 ≤ A)
    (hj : ∀ i, 0 < τ i → W.CanJoin (τ i) i (a i)) :
    W.Run (initial D) (pending τ) (budget τ a A) a where
  good := hg
  end_empty := by
    rw [hl]
    exact eq_empty_of_forall_notMem fun i hi => (ht i).not_gt (mem_pending.mp hi)
  fewer t _ := pending_anti τ (Nat.le_succ t)
  nonneg _ _ := mul_nonneg (prod_nonneg fun i hi => ha i (mem_pending.mp (mem_sdiff.mp hi).1)) hA
  amount t _ := budget_succ τ a A t
  join t _ i hi := by
    rw [← mem_release.mp hi]
    exact hj i (mem_pending.mp (mem_sdiff.mp hi).1 |>.pos)
  close t _ _ _ _ _ _ c := by
    rw [hb] at c
    obtain ⟨h₁,h₂,h₃⟩ := close_shifted hP (hc t) c
    exact ⟨h₁,h₂,fun U hU => by rw [hf]; exact h₃ U hU⟩
  free t _ _ _ i hi := by
    rw [hb] at hi
    obtain ⟨C,hC,hiC,hq⟩ := hi
    refine ⟨C,hC,hiC,fun U hU => ?_⟩
    rw [hf]
    exact apart_shifted (hc t) hq hU
  open_slot t s hr _ i hi := by
    rw [hb, hl] at hr
    rw [hb]
    exact (hc t i (mem_sdiff.mp hi).1).free hP hD (hcover i) hr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
