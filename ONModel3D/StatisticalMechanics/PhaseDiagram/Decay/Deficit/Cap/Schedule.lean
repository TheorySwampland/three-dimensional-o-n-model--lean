module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Energy

/-! An adapted subdivision with deterministic control through the endpoint. End the
current interval just before any child would exceed the threshold. The report between
successive intervals is handled separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Schatten

variable {W : Type} [Fintype W] {T : Schatten.Tree W} {H : ℕ} {C : ℝ}
    {α : W → ℕ} {j k : ℕ} {ω η : W}

namespace Energy

variable (X : Energy T H C) (d : ℝ)

/-- A possible terminal time for the piece starting at `α`. -/
def hits (α : W → ℕ) (ω : W) (k : ℕ) : Prop :=
  H ≤ k ∨ α ω ≤ k ∧ ∃ η, T.same k ω η ∧ d ≤ X.price (α ω) (k+1) η

theorem reaches (α : W → ℕ) (ω) : ∃ k, X.hits d α ω k := ⟨H,Or.inl le_rfl⟩

open scoped Classical in
def finish (α : W → ℕ) (ω : W) : ℕ := Nat.find (X.reaches d α ω)

/-- A single report can separate the consecutive pieces. -/
def next (α : W → ℕ) (ω : W) : ℕ := min (X.finish d α ω + 1) H

theorem hit (α : W → ℕ) (ω) : X.hits d α ω (X.finish d α ω) := by
  classical
  exact Nat.find_spec (X.reaches d α ω)

theorem minimal (h : X.hits d α ω k) : X.finish d α ω ≤ k := by
  classical
  exact Nat.find_min' (X.reaches d α ω) h

theorem finish_le (α : W → ℕ) (ω) : X.finish d α ω ≤ H := X.minimal d (.inl le_rfl)

theorem le_finish (ha : Cut T H α) (ω) : α ω ≤ X.finish d α ω := by
  rcases X.hit d α ω with h | h
  · exact (ha.le ω).trans h
  exact h.1

theorem hits_same (ha : Cut T H α) (hs : T.same k ω η) (h : X.hits d α ω k) :
    X.hits d α η k := by
  rcases h with h | ⟨h,z,he,hz⟩
  · exact .inl h
  rw [hits,ha.agree k ω η hs h]
  exact .inr ⟨h,z,(T.equiv k).trans ((T.equiv k).symm hs) he,hz⟩

theorem finish_cut (ha : Cut T H α) : Cut T H (X.finish d α) := by
  refine ⟨X.finish_le d α,fun k ω η hs h => ?_⟩
  have h₁ : X.finish d α η ≤ X.finish d α ω :=
    X.minimal d (X.hits_same d ha (T.anti h hs) (X.hit d α ω))
  exact le_antisymm h₁ (X.minimal d (X.hits_same d ha
    (T.anti (h₁.trans h) ((T.equiv k).symm hs)) (X.hit d α η)))

theorem next_cut (ha : Cut T H α) : Cut T H (X.next d α) := by
  refine ⟨fun _ => min_le_right _ _,fun k ω η hs h => ?_⟩
  have he : X.finish d α ω ≤ k :=
    (le_min (Nat.le_succ _) (X.finish_le d α ω)).trans h
  rw [next,next,(X.finish_cut d ha).agree _ _ _ hs he]

theorem le_next (ha : Cut T H α) (ω) : α ω ≤ X.next d α ω :=
  le_min ((X.le_finish d ha ω).trans (Nat.le_succ _)) (ha.le ω)

theorem small (hd : 0 < d) (hj : α ω ≤ j) (hk : j ≤ X.finish d α ω) :
    X.price (α ω) j ω < d := by
  rcases hj.eq_or_lt with h | h
  · rw [← h,X.diag]; exact hd
  by_contra! he
  have h₁ : X.hits d α ω (j-1) := by
    refine .inr ⟨by omega,ω,(T.equiv _).refl ω,?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]
  have := X.minimal d h₁
  omega

/-- Successive starting times. -/
def start (s : ℕ) : ℕ → W → ℕ
  | 0 => fun _ => s
  | n+1 => X.next d (start s n)

variable {s : ℕ}

theorem start_cut (hs : s ≤ H) (n : ℕ) : Cut T H (X.start d s n) := by
  induction n with
  | zero => exact ⟨fun _ => hs,fun _ _ _ _ _ => rfl⟩
  | succ n ih => exact X.next_cut d ih

theorem start_mono (hs : s ≤ H) (ω : W) : Monotone (fun n => X.start d s n ω) :=
  monotone_nat_of_le_succ fun n => X.le_next d (X.start_cut d hs n) ω

theorem start_le (hs : s ≤ H) (n : ℕ) (ω : W) : s ≤ X.start d s n ω :=
  X.start_mono d hs ω (Nat.zero_le n)

/-- Once the `n`-th start reaches the horizon, every earlier report is either inside
a piece or is its last report. -/
theorem cover {n : ℕ} (he : X.start d s n ω = H) (hj : s ≤ j) (hh : j < H) :
    ∃ i < n, X.start d s i ω ≤ j ∧ j ≤ X.finish d (X.start d s i) ω := by
  have h : ∃ i, j < X.start d s i ω := ⟨n,by rw [he]; exact hh⟩
  have h₁ : Nat.find h ≤ n := Nat.find_min' h (by rw [he]; exact hh)
  have h₂ := Nat.find_spec h
  have h₃ : 0 < Nat.find h := by
    by_contra! h₄
    rw [Nat.eq_zero_of_le_zero h₄,start] at h₂
    exact (not_lt.mpr hj) h₂
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero h₃.ne'
  rw [hi] at h₁ h₂
  refine ⟨i,h₁,le_of_not_gt (Nat.find_min h (by omega : i < Nat.find h)),?_⟩
  rw [start,next] at h₂
  exact Nat.le_of_lt_succ (lt_min_iff.mp h₂).1

end Energy

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
