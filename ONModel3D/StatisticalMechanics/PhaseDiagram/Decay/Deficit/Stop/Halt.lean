module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Block
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Span

/-! The common stop of a family of adapted conditions, positive/controller.md, the section on the
start and the common stop. A step is taken while all conditions held up to its time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

variable {Ω : Type} {act : ℕ → Ω → Prop} {k : ℕ} {ω : Ω}

/-- The conditions held up to a time. -/
def live (act : ℕ → Ω → Prop) (k : ℕ) (ω : Ω) : Prop := ∀ j ≤ k, act j ω

/-- The number of the steps which are taken before a time. -/
def clock (act : ℕ → Ω → Prop) (k : ℕ) (ω : Ω) : ℕ := by
  classical exact #{i ∈ range k | live act i ω}

theorem live_anti {i : ℕ} (h : i ≤ k) (hk : live act k ω) : live act i ω :=
  fun j hj => hk j (hj.trans h)

theorem clock_le : clock act k ω ≤ k := by
  classical
  rw [clock]
  exact (card_filter_le _ _).trans_eq (card_range k)

theorem clock_live (h : live act k ω) : clock act k ω = k := by
  classical
  rw [clock,filter_true_of_mem fun i hi => live_anti (mem_range.mp hi).le h,card_range]

theorem clock_succ (h : live act k ω) : clock act (k+1) ω = k + 1 := by
  classical
  rw [clock,filter_true_of_mem fun i hi => live_anti (Nat.lt_succ_iff.mp (mem_range.mp hi)) h,
    card_range]

theorem clock_stay (h : ¬ live act k ω) : clock act (k+1) ω = clock act k ω := by
  classical
  rw [clock,clock,range_add_one,filter_insert,ite_eq_right h]

theorem clock_zero : clock act 0 ω = 0 := by simp [clock]

/-- A stopped time is zero or follows a step which is taken. -/
theorem clock_pred : clock act k ω = 0 ∨ ∃ i < k, live act i ω ∧ clock act k ω = i + 1 := by
  induction k with
  | zero => exact .inl clock_zero
  | succ k ih =>
    by_cases h : live act k ω
    · exact .inr ⟨k,k.lt_succ_self,h,clock_succ h⟩
    · rw [clock_stay h]
      exact ih.imp id fun ⟨i,hi,h₁⟩ => ⟨i,hi.trans k.lt_succ_self,h₁⟩

variable [Fintype Ω] {T : Tree Ω}

theorem live_known (h : ∀ j ≤ k, T.Known j (act j)) : T.Known k (live act k) := fun ω ω' hs =>
  propext ⟨fun h₁ j hj => (h j hj ω ω' (T.anti hj hs)) ▸ h₁ j hj,
    fun h₁ j hj => (h j hj ω ω' (T.anti hj hs)).symm ▸ h₁ j hj⟩

theorem clock_known (h : ∀ j < k, T.Known j (act j)) : T.Known k (clock act k) := fun ω ω' hs => by
  classical
  rw [clock,clock]
  congr 1
  refine filter_congr fun i hi => ?_
  have hi' := mem_range.mp hi
  have h₁ : live act i ω = live act i ω' :=
    live_known (fun j hj => h j (hj.trans_lt hi')) ω ω' (T.anti hi'.le hs)
  rw [h₁]

/-- A family at the stopped time. -/
def halted {E : Type} (act : ℕ → Ω → Prop) (G : ℕ → Ω → E) (k : ℕ) (ω : Ω) : E := G (clock act k ω) ω

theorem halted_known {E : Type} {G : ℕ → Ω → E} (hG : ∀ j ≤ k, T.Known j (G j))
    (h : ∀ j < k, T.Known j (act j)) : T.Known k (halted act G k) := fun ω ω' hs => by
  have h₁ : clock act k ω = clock act k ω' := clock_known h ω ω' hs
  rw [halted,halted,← h₁]
  exact hG _ clock_le ω ω' (T.anti clock_le hs)

theorem Kernel.zero {X : Type} : Kernel (0 : X → X → ℝ) :=
  ⟨fun _ _ => rfl,fun n _ p z => by simp⟩

omit [Fintype Ω] in
theorem held_kernel {X : Type} {Λ : ℕ → Ω → X → X → ℝ} {on : ℕ → Ω → Prop}
    (h : ∀ k ω, on k ω → Kernel (Λ k ω)) (k : ℕ) (ω : Ω) : Kernel (held on Λ k ω) := by
  by_cases h₁ : on k ω
  · rw [held_on h₁]
    exact h k ω h₁
  · rw [held_off h₁]
    exact Kernel.zero

omit [Fintype Ω] in
/-- The step of the stopped tables. -/
theorem halted_step {X : Type} {G H F Λ : ℕ → Ω → X → X → ℝ} {ε : ℕ → Ω → ℝ} {K : ℕ}
    (hs : ∀ k < K, ∀ ω x y, G (k+1) ω x y - G k ω x y = ε k ω * H k ω x y + F k ω x y - Λ k ω x y)
    (k : ℕ) (hk : k < K) (ω : Ω) (x y : X) :
    halted act G (k+1) ω x y - halted act G k ω x y =
      ε k ω * held (live act) H k ω x y + held (live act) F k ω x y - held (live act) Λ k ω x y := by
  by_cases h : live act k ω
  · rw [halted,halted,clock_live h,clock_succ h,held_on h,held_on h,held_on h]
    exact hs k hk ω x y
  · rw [halted,halted,clock_stay h,held_off h,held_off h,held_off h]
    simp

/-- The tables of one label up to the common stop, in moments. -/
theorem halted_bound (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) : ∃ B > 0,
    ∀ (Ω : Type) [Fintype Ω] (T : Tree Ω), T.Regular κ → ∀ (K : ℕ) (ε : ℕ → Ω → ℝ), Row.Noise T K ε →
      ∀ (act : ℕ → Ω → Prop), (∀ j ≤ K, T.Known j (act j)) →
      ∀ (n X : Type) [Fintype n] [DecidableEq n] (e : n → ℕ) (c : n → ℝ) (p : n → X)
        (G H F Λ : ℕ → Ω → X → X → ℝ), (∀ a, e a ≤ K) → (∀ k ω, Kernel (G k ω)) →
        (∀ k ω, Kernel (Λ k ω)) → (∀ k < K, T.Known k (H k)) → (∀ k ω x y, H k ω x y = H k ω y x) →
        (∀ k < K, ∀ ω x y, G (k+1) ω x y - G k ω x y =
          ε k ω * H k ω x y + F k ω x y - Λ k ω x y) →
        ∀ C : Ω → Matrix n n ℝ, (∀ ω, (C ω).PosSemidef) →
          (∀ ω, ∀ s ≤ K, Below (∑ k ∈ range s, lift e c p k (held (live act) F k ω)) (C ω)) →
          let start := T.moment (4*r) (fun ω => norm 4 (frozen e c p (fun k => G k ω) 0)) +
            T.moment (4*r) (fun ω => norm 4 (stack K fun k => lift e c p k (held (live act) H k ω))) +
              T.moment (4*r) (fun ω => norm 4 (C ω))
          ∃ D : Ω → Matrix n n ℝ, (∀ ω, (D ω).PosSemidef) ∧
            (∀ ω, ∀ s ≤ K, Below (cut e s (frozen e c p (fun k => halted act G k ω) s)) (D ω)) ∧
            T.moment (4*r) (fun ω => norm 4 (D ω)) ≤ B * start ∧
            T.moment (4*r) (fun ω => norm 4 (∑ k ∈ range K,
              lift e c p k (held (live act) Λ k ω))) ≤ B * start := by
  obtain ⟨B,hB,h⟩ := block_bound r hr hκ
  refine ⟨B,hB,fun Ω _ T hT K ε hε act ha n X _ _ e c p G H F Λ he hG hΛ hH hHs hs C hC hF => ?_⟩
  have h₁ := h Ω T hT K ε hε n X e c p (halted act G) (held (live act) H) (held (live act) F)
    (held (live act) Λ) he (fun k ω => hG _ ω) (held_kernel fun k ω _ => hΛ k ω)
    (fun k hk => held_known (live_known fun j hj => ha j (by omega)) (hH k hk))
    (fun k ω x y => by
      by_cases h₂ : live act k ω
      · rw [held_on h₂,hHs]
      · rw [held_off h₂]
        rfl)
    (halted_step hs) C hC hF
  have h₂ (ω : Ω) : frozen e c p (fun k => halted act G k ω) 0 = frozen e c p (fun k => G k ω) 0 := by
    ext a b
    simp only [frozen,of_apply,halted,Nat.zero_min,clock_zero]
  simp only [h₂] at h₁
  exact h₁

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
