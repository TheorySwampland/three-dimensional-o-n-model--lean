module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Ordinary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Count

/-! The simultaneous subdivision by the unmarked low martingales. A unit is also
charged on losing one of the hypotheses at the next time. This keeps all center and
static estimates valid at the endpoints where optional sampling is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open MeasureTheory Finset Report

open Table.Partition (size size_nonneg)

namespace Trial

variable {N : ℕ+} {S : Finset Site} {K r : ℕ} (T : Trial N S K r)
    {a b δ : ℝ} {k l : ℕ} {ξ : Record K}

/-- All hypotheses continue to hold, starting at the first report of this test. -/
def Live (a : ℝ) (k : ℕ) (ξ : Record K) : Prop :=
  ∀ l, T.start ≤ l → l ≤ k → T.Good l ξ ∧ T.BoundAt l ξ ∧ T.Ordinary a l ξ

theorem live_known (a : ℝ) (k : ℕ) : T.tree.Known k (T.Live a k) := by
  have h₁ (ξ η) (he : Same k ξ η) (h : T.Live a k ξ) : T.Live a k η := by
    intro l hl hk
    rw [← T.knowGood l ξ η (he.mono hk),← T.knowBoundAt l ξ η (he.mono hk),
      ← T.knowOrdinary a l ξ η (he.mono hk)]
    exact h l hl hk
  exact fun ξ η he => propext ⟨h₁ ξ η he,h₁ η ξ (Same.symm he)⟩

theorem live_anti (a : ℝ) (j k : ℕ) (h : j ≤ k) (ξ) (hl : T.Live a k ξ) :
    T.Live a j ξ := fun l hs he => hl l hs (he.trans h)

def total (e : Fin r) (B : Finset (Fin r)) : ℝ :=
  T.tree.mean (fun ξ => size (T.M e Set.univ B T.H ξ)^2)

/-- Total cost bound. -/
def totalCost : ℝ := 1 + ∑ e : Fin r, ∑ B ∈ small r, T.total e B

theorem totalCost_le (hr : 1 ≤ r) (hb : 0 ≤ b) (h : T.Moment b) :
    T.totalCost ≤ 1 + r * (4 * (r:ℝ)^3 * b^2) := by
  refine add_le_add le_rfl ?_
  refine (sum_le_sum (g := fun _ => 4 * (r:ℝ)^3 * b^2) fun e _ => ?_).trans_eq ?_
  · refine (sum_le_sum (g := fun _ => b^2) fun B hB =>
      T.moment_square hb h e (small_iff.mp hB)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (small_count hr) (sq_nonneg _)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The energy used to subdivide the test segment. -/
def energy (a : ℝ) : Energy T.tree T.H T.totalCost :=
  (Energy.gate (T.Live a) (T.live_known a) (T.live_anti a) T.H).add
    (Energy.sum univ (a := fun e => ∑ B ∈ small r, T.total e B)
      fun e => Energy.sum (small r) (a := T.total e)
        fun B => (T.M_closed e Set.univ B).displacement)

theorem price_lt (h : T.Live a k ξ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hp : (T.energy a).price k l ξ < δ^2) :
    T.Live a l ξ ∧ ∀ (e : Fin r) (B : Finset (Fin r)), #B ≤ 3 →
      size (fun x => T.M e Set.univ B l ξ x - T.M e Set.univ B k ξ x) ≤ δ := by
  classical
  let c (e : Fin r) (B : Finset (Fin r)) :=
    size (fun x => T.M e Set.univ B l ξ x - T.M e Set.univ B k ξ x)^2
  have hc (e B) : 0 ≤ c e B := sq_nonneg _
  have h₀ (e) : 0 ≤ ∑ B ∈ small r, c e B := sum_nonneg fun B _ => hc e B
  change (if T.Live a l ξ then 0 else 1) - (if T.Live a k ξ then 0 else 1) +
    ∑ e, ∑ B ∈ small r, c e B < δ^2 at hp
  rw [ite_eq_left h,sub_zero] at hp
  have hl : T.Live a l ξ := by
    by_contra hn
    rw [ite_eq_right hn] at hp
    exact (not_lt.mpr (le_add_of_nonneg_right (sum_nonneg fun e _ => h₀ e)))
      (hp.trans_le (pow_le_one₀ hδ.le hδ'))
  rw [ite_eq_left hl,zero_add] at hp
  refine ⟨hl,fun e B hB => le_of_pow_le_pow_left₀ (show 2 ≠ 0 from two_ne_zero) hδ.le ?_⟩
  exact (single_le_sum (fun i _ => hc e i) (small_iff.mpr hB)).trans
    ((single_le_sum (fun i _ => h₀ i) (mem_univ e)).trans hp.le)

/-- One subinterval, including both sampling times. -/
structure Slice (a δ : ℝ) where
  lo : Record K → ℕ
  hi : Record K → ℕ
  first : Cut T.tree T.H lo
  last : Cut T.tree T.H hi
  start : ∀ ξ, T.start ≤ lo ξ
  ordered : ∀ ξ, lo ξ ≤ hi ξ
  safe : ∀ ξ, T.Live a (lo ξ) ξ → T.Live a (hi ξ) ξ
  bound : ∀ ξ, T.Live a (lo ξ) ξ → ∀ k, lo ξ ≤ k → k ≤ hi ξ →
    ∀ (e : Fin r) (B : Finset (Fin r)), #B ≤ 3 →
    size (fun x => T.M e Set.univ B k ξ x - T.M e Set.univ B (lo ξ) ξ x) ≤ δ

theorem start_H : T.start ≤ T.H := T.seg.trans (Nat.le_succ _)

def slice (a : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (i : ℕ) : T.Slice a δ where
  lo := (T.energy a).start (δ^2) T.start i
  hi := (T.energy a).finish (δ^2) ((T.energy a).start (δ^2) T.start i)
  first := (T.energy a).start_cut _ T.start_H i
  last := (T.energy a).finish_cut _ ((T.energy a).start_cut _ T.start_H i)
  start := (T.energy a).start_le _ T.start_H i
  ordered := (T.energy a).le_finish _ ((T.energy a).start_cut _ T.start_H i)
  safe ξ h := (T.price_lt h hδ hδ' ((T.energy a).small _ (by positivity)
    ((T.energy a).le_finish _ ((T.energy a).start_cut _ T.start_H i) ξ) le_rfl)).1
  bound _ h k hl hk := (T.price_lt h hδ hδ'
    ((T.energy a).small _ (by positivity) hl hk)).2

theorem split (a : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (n : ℕ) {ε : ℝ}
    (he : T.totalCost ≤ δ^2/4 * (n*ε)) :
    ∃ f : Fin n → T.Slice a δ, Usually T.tree (fun ξ => ∀ k, T.start ≤ k → k ≤ T.stop →
      ∃ i, (f i).lo ξ ≤ k ∧ k ≤ (f i).hi ξ) ε := by
  let E := T.energy a
  have hc := E.chance (δ^2) (T.P.tree_regular T.reg) T.start_H (sq_nonneg δ) n
  have hn : 0 < (n:ℝ) := by
    by_contra! hn
    have h₀ : 0 ≤ ∑ e : Fin r, ∑ B ∈ small r, T.total e B :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => Schatten.Tree.mean_nonneg fun _ => sq_nonneg _
    rw [le_antisymm hn n.cast_nonneg,zero_mul,mul_zero,totalCost] at he
    linarith
  have hb : T.tree.mean (fun ξ => if E.start (δ^2) T.start n ξ < T.H then 1 else 0) ≤ ε :=
    le_of_mul_le_mul_left (le_of_mul_le_mul_left (hc.trans he) (by positivity)) hn
  have h : Usually T.tree (fun ξ => E.start (δ^2) T.start n ξ = T.H) ε := by
    refine le_trans (Schatten.Tree.mean_mono fun ξ => ?_) hb
    unfold miss
    have h₀ := (E.start_cut (δ^2) T.start_H n).le ξ
    split_ifs <;> norm_num
    omega
  refine ⟨fun i => T.slice a hδ hδ' i.val,h.imp ?_⟩
  intro ξ hξ k hk hk'
  obtain ⟨i,hi,hl,he⟩ := E.cover (δ^2) hξ hk (Nat.lt_succ_of_le hk')
  exact ⟨⟨i,hi⟩,hl,he⟩

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
