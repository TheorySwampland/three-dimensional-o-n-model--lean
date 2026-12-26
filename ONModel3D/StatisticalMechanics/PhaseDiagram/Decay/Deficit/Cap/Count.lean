module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Schedule

/-! A bound for the expected number of adapted pieces. A cut because of the
other child is charged using the regularity of the binary report tree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Schatten

namespace Energy

variable {W : Type} [Fintype W] {T : Schatten.Tree W} {H : ℕ} {C : ℝ}
  {α : W → ℕ} {s : ℕ} (X : Energy T H C) (d : ℝ)

theorem next_expected (hr : T.Regular (1/4)) (ha : Cut T H α) (ω : W)
    (h : X.next d α ω < H) :
    d/4 ≤ T.cond (X.finish d α ω) (fun η => X.price (α η) (X.next d α η) η) ω := by
  let b := X.finish d α ω
  have hb : b < H := lt_of_le_of_lt
    (le_min (Nat.le_succ _) (X.finish_le d α ω)) h
  obtain ⟨hl,η,hs,hd⟩ := (X.hit d α ω).resolve_left (not_le.mpr hb)
  have eq (z) (he : T.same b ω z) :
      X.price (α z) (X.next d α z) z = X.price (α ω) (b+1) z := by
    rw [next,(X.finish_cut d ha).agree b ω z he le_rfl,ha.agree b ω z he hl,min_eq_left hb]
  rw [local_cond (Y := X.price (α ω) (b+1)) eq,T.known_cond b _ ω η hs]
  have hl' : α ω ≤ b+1 := hl.trans (Nat.le_succ _)
  exact (show d/4 ≤ 1/4 * X.price (α ω) (b+1) η by linarith).trans
    (hr.le_cond (X.pos _ _ hl') (X.known _ _ hl' hb) η)

theorem next_count (hr : T.Regular (1/4)) (ha : Cut T H α) :
    d/4 * T.mean (fun ω => if X.next d α ω < H then 1 else 0) ≤
      X.potential (X.next d α) - X.potential α := by
  rw [← X.step _ _ ha (X.next_cut d ha) (X.le_next d ha),← T.mean_mul,
    ← (X.finish_cut d ha).mean (fun ω => X.price (α ω) (X.next d α ω) ω)]
  refine Tree.mean_mono fun ω => ?_
  by_cases h : X.next d α ω < H
  · rw [ite_eq_left h,mul_one]; exact X.next_expected d hr ha ω h
  rw [ite_eq_right h,mul_zero]
  exact Tree.cond_nonneg (fun η => X.pos _ _ (X.le_next d ha η) η) ω

theorem count (hr : T.Regular (1/4)) (hs : s ≤ H) (n : ℕ) :
    d/4 * (∑ i ∈ range n, T.mean (fun ω => if X.start d s (i+1) ω < H then 1 else 0)) ≤ C := by
  rw [mul_sum]
  refine (sum_le_sum fun i _ => X.next_count d hr (X.start_cut d hs i)).trans ?_
  have h : (∑ i ∈ range n, (X.potential (X.next d (X.start d s i)) - X.potential (X.start d s i))) =
      X.potential (X.start d s n) - X.potential (X.start d s 0) :=
    sum_range_sub (fun i => X.potential (X.start d s i)) n
  rw [h]
  exact (sub_le_self _ (X.lower _ (X.start_cut d hs _))).trans (X.upper _ (X.start_cut d hs _))

/-- The chance of needing more than the prescribed number of pieces. -/
theorem chance (hr : T.Regular (1/4)) (hs : s ≤ H) (hd : 0 ≤ d) (n : ℕ) :
    d/4 * (n * T.mean (fun ω => if X.start d s n ω < H then 1 else 0)) ≤ C := by
  refine le_trans ?_ (X.count d hr hs n)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← nsmul_eq_mul,← card_range n,← sum_const]
  simp only [card_range]
  refine sum_le_sum fun i hi => Tree.mean_mono fun ω => ?_
  have h := X.start_mono d hs ω (show i+1 ≤ n from mem_range.mp hi)
  dsimp only at h
  split_ifs <;> norm_num
  omega

end Energy

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
