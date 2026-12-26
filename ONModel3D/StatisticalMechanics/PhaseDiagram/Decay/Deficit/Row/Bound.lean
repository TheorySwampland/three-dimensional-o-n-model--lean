module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Path
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Jump

/-! The bound of the martingale of one layer along one path, slow/far.md (12), from
the bounds of the two finite variations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel)

variable {R C J Λ : Type} [Fintype R] [Fintype C] [Fintype J] [Fintype Λ] [DecidableEq R]
  {σ K : ℕ} {N M F D : ℕ → Matrix R C ℝ} {A : ℕ → Matrix R R ℝ} {ε : ℕ → ℝ} {e : C → ℕ}
  {L : Matrix C C ℝ} {E : Matrix R R ℝ} {S β b r : ℝ} {lab : ℕ → Λ} {X : Matrix C J ℝ}
  {lo hi : J → ℕ}


open scoped Classical in
/-- The martingale on the rectangles. -/
def run (A : ℕ → Matrix R R ℝ) (β : ℝ) (lab : ℕ → Λ) (X : Matrix C J ℝ) (lo hi : J → ℕ)
    (ε : ℕ → ℝ) (N : ℕ → Matrix R C ℝ) (u : ℕ) (p : J × Λ × R) : ℝ :=
  ∑ j ∈ range u, if (lo p.1 ≤ j ∧ j < hi p.1) ∧ lab j = p.2.1 then
    (gate A β j *ᵥ (N j *ᵥ X.col p.1)) p.2.2 * ε j else 0

open scoped Classical in
/-- The last steps of the segments. -/
def tail' (A : ℕ → Matrix R R ℝ) (β : ℝ) (lab : ℕ → Λ) (X : Matrix C J ℝ) (lo hi : J → ℕ)
    (ε : ℕ → ℝ) (N : ℕ → Matrix R C ℝ) (u : ℕ) (p : J × Λ × R) : ℝ :=
  ∑ j ∈ range u, if (lo p.1 ≤ j ∧ j < hi p.1) ∧ lab j = p.2.1 ∧ Stop lab j then
    (gate A β j *ᵥ (N j *ᵥ X.col p.1)) p.2.2 * ε j else 0

theorem six_sq (a b c d e f : ℝ) : (a - b + c - d - e + f)^2 ≤
    6 * (a^2 + b^2 + c^2 + d^2 + e^2 + f^2) := by
  nlinarith [sq_nonneg (a+b), sq_nonneg (a-c), sq_nonneg (a+d), sq_nonneg (a+e), sq_nonneg (a-f),
    sq_nonneg (b+c), sq_nonneg (b-d), sq_nonneg (b-e), sq_nonneg (b+f), sq_nonneg (c+d),
    sq_nonneg (c+e), sq_nonneg (c-f), sq_nonneg (d-e), sq_nonneg (d+f), sq_nonneg (e+f)]

omit [DecidableEq R] in
theorem sum_triple (f : J × Λ × R → ℝ) : ∑ p, f p = ∑ l, ∑ μ, ∑ ρ, f (l,μ,ρ) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun l _ => Fintype.sum_prod_type _

/-- The last time of a segment is shared by all columns. It suffices to bound the energy of
the chosen columns at each step, even if the event that the step is last is unknown at its start. -/
theorem tail_le_of_mul (hA : ∀ j, (A j)ᵀ = A j) (hε : ∀ j < K, ε j ^ 2 ≤ 9/4) (hβ : 0 < β)
    (hlab : Fibered lab) {u : ℕ} (hu : u ≤ K) [DecidableEq Λ] {n : ℕ}
    (hn : #((range K).image lab) ≤ n) {t : ℝ} (ht : 0 ≤ t) (hmul : ∀ j < K, total (N j * X) ≤ t) :
    ∑ p, tail' A β lab X lo hi ε N u p ^ 2 ≤ 9/4 * (n * t) := by
  classical
  let g : ℕ → J → ℝ := fun j l => ∑ ρ, (N j *ᵥ X.col l) ρ ^ 2
  have hg (j l) : 0 ≤ g j l := sum_nonneg fun _ _ => sq_nonneg _
  have h1 (l : J) (μ : Λ) : ∑ ρ, tail' A β lab X lo hi ε N u (l,μ,ρ) ^ 2 ≤
      ∑ j ∈ range K, if lab j = μ ∧ Stop lab j then 9/4 * g j l else 0 := by
    have h0 (j : ℕ) : 0 ≤ if lab j = μ ∧ Stop lab j then 9/4 * g j l else 0 := by
      split_ifs
      · exact mul_nonneg (by norm_num) (hg j l)
      · exact le_rfl
    by_cases h2 : ∃ j < u, (lo l ≤ j ∧ j < hi l) ∧ lab j = μ ∧ Stop lab j
    · obtain ⟨j,hj,h2⟩ := h2
      have h3 (ρ : R) : tail' A β lab X lo hi ε N u (l,μ,ρ) =
          (gate A β j *ᵥ (N j *ᵥ X.col l)) ρ * ε j := by
        rw [tail', sum_eq_single j]
        · exact ite_eq_left h2
        · intro i _ hi
          exact ite_eq_right fun h' => hi (hlab.stop_inj h'.2.2 h2.2.2 (h'.2.1.trans h2.2.1.symm))
        · intro h'; exact absurd (mem_range.mpr hj) h'
      simp only [h3, mul_pow]
      rw [← sum_mul]
      refine le_trans ?_ (single_le_sum (fun i _ => h0 i) (mem_range.mpr (hj.trans_le hu)))
      rw [ite_eq_left h2.2, mul_comm]
      exact mul_le_mul (hε j (by omega)) (gate_le hA hβ j _)
        (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    · refine le_trans (le_of_eq (sum_eq_zero fun ρ _ => ?_)) (sum_nonneg fun j _ => h0 j)
      rw [tail', sum_eq_zero, zero_pow two_ne_zero]
      intro j hj
      exact ite_eq_right fun h' => h2 ⟨j, mem_range.mp hj, h'⟩
  rw [sum_triple]
  refine (sum_le_sum fun l _ => sum_le_sum fun μ _ => h1 l μ).trans ?_
  have h2 : ∑ l, ∑ μ, ∑ j ∈ range K, (if lab j = μ ∧ Stop lab j then 9/4 * g j l else 0) =
      ∑ j ∈ range K with Stop lab j, 9/4 * ∑ l, g j l := by
    rw [sum_filter]
    simp only [sum_comm (s := (univ : Finset Λ))]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h3
    · rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [sum_eq_single (lab j)]
      · simp [h3]
      · intro μ _ hμ; exact ite_eq_right fun h' => hμ h'.1.symm
      · simp
    · exact sum_eq_zero fun l _ => sum_eq_zero fun μ _ => ite_eq_right fun h' => h3 h'.2
  rw [h2]
  have h3 (j : ℕ) (hj : j < K) : ∑ l, g j l ≤ t := by
    refine le_trans (le_of_eq ?_) (hmul j hj)
    rw [← total_transpose]; rfl
  refine (sum_le_card_nsmul _ _ (9/4 * t) fun j hj => ?_).trans ?_
  · exact mul_le_mul_of_nonneg_left (h3 j (mem_range.mp (mem_filter.mp hj).1)) (by norm_num)
  · have h4 : #{j ∈ range K | Stop lab j} ≤ n := by
      refine (card_le_card_of_injOn lab (fun j hj => mem_coe.mpr (mem_image_of_mem lab
        (mem_filter.mp hj).1)) fun i hi j hj hij => ?_).trans hn
      exact hlab.stop_inj (mem_filter.mp hi).2 (mem_filter.mp hj).2 hij
    rw [nsmul_eq_mul]
    have h5 : (#{j ∈ range K | Stop lab j} : ℝ) ≤ n := by exact_mod_cast h4
    have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 9/4 * t by positivity)
    linarith

/-- The terminal steps with the cost of the tested increments, onset/jump.md (2). -/
theorem tail_le_of_jump (hA : ∀ j, (A j)ᵀ = A j) (hε : ∀ j < K, ε j ^ 2 ≤ 9/4)
    (hβ : 0 < β) (hlab : Fibered lab) {u : ℕ} (hu : u ≤ K) [DecidableEq Λ] {n : ℕ}
    (hn : #((range K).image lab) ≤ n) (hS : 0 ≤ S) (h : ∀ j < K, Jump (N j) S)
    (hr : 1 ≤ r) (hb : 1 ≤ b) (ht : total X ≤ r) (ho : Op X b) :
    ∑ p, tail' A β lab X lo hi ε N u p ^ 2 ≤ 9/4 * (n * (b^2 * r^(99/200:ℝ) * S)) :=
  tail_le_of_mul hA hε hβ hlab hu hn (by positivity) fun j hj => h j hj X r b hr hb ht ho

theorem tail_le (h : Rows σ K N M F D A ε e L E S) (hβ : 0 < β) (hX : Op X b) (hb : 0 ≤ b)
    (hlab : Fibered lab) {u : ℕ} (hu : u ≤ K) [DecidableEq Λ] {n : ℕ}
    (hn : #((range K).image lab) ≤ n) (hS : 0 ≤ S) :
    ∑ p, tail' A β lab X lo hi ε N u p ^ 2 ≤ 9/4 * (n * (b * S)) := by
  refine tail_le_of_mul h.symm h.noise hβ hlab hu hn (mul_nonneg hb hS) fun j hj => ?_
  exact (total_mul_right (hX.transpose hb) (N j)).trans (mul_le_mul_of_nonneg_left (h.small j hj) hb)

/-- Summation by parts with any upper bound on the square sum of the terminal steps. -/
theorem path_bound_of_tail (h : Rows σ K N M F D A ε e L E S) (hf : Family σ K e X lo hi b r)
    (hβ : 0 < β) (hlab : Fibered lab) {u : ℕ} (hu : u ≤ K) [DecidableEq Λ] {n : ℕ}
    (hn : #((range K).image lab) ≤ n) {t tF tD : ℝ}
    (ht : ∑ p, tail' A β lab X lo hi ε N u p ^ 2 ≤ t)
    (hF : ∑ p, part A β lab X lo hi u F p ^ 2 ≤ tF)
    (hD : ∑ p, part A β lab X lo hi u D p ^ 2 ≤ tD) :
    ∑ p, run A β lab X lo hi ε N u p ^ 2 ≤ 6 * (2 * (n * (β * ∑ l, X.col l ⬝ᵥ L *ᵥ X.col l)) +
      b * (√(#(losses A β K) : ℝ) * √(total E)) + tF + tD + t) := by
  classical
  let P : J × Λ → ℕ → Prop := fun p j =>
    ((lo p.1 ≤ j ∧ j < hi p.1) ∧ lab j = p.2 ∧ ¬ Stop lab j) ∧ j < u
  have hP (p : J × Λ) : ∃ a c, a ≤ c ∧ c ≤ K ∧ ∀ j, P p j ↔ a ≤ j ∧ j < c := by
    refine exists_interval (fun i j k hij hjk hi hk => ?_) fun j hj => hj.2.trans_le hu
    have h1 : lab j = lab i := hlab i j k hij hjk (hi.1.2.1.trans hk.1.2.1.symm)
    refine ⟨⟨⟨hi.1.1.1.trans hij, hjk.trans_lt hk.1.1.2⟩, h1.trans hi.1.2.1, fun h2 => ?_⟩,
      hjk.trans_lt hk.2⟩
    obtain rfl | hlt := hjk.eq_or_lt
    · exact hk.1.2.2 h2
    · exact h2 ((hlab i (j+1) k (by omega) hlt (hi.1.2.1.trans hk.1.2.1.symm)).trans h1.symm)
  choose a c hac hcK hPi using hP
  let ends : (J × Λ → ℕ) → J × Λ × R → ℝ := fun d p => if a (p.1,p.2.1) < c (p.1,p.2.1) then
    (gate A β (d (p.1,p.2.1)) *ᵥ (M (d (p.1,p.2.1)) *ᵥ X.col p.1)) p.2.2 else 0
  let mid : J × Λ × R → ℝ := fun p => ∑ j ∈ range K, if P (p.1,p.2.1) j then
      ((gate A β j - gate A β (j+1)) *ᵥ (M (j+1) *ᵥ X.col p.1)) p.2.2 else 0
  -- the identity on one rectangle
  have h1 (p : J × Λ × R) : run A β lab X lo hi ε N u p = ends c p - ends a p + mid p -
      part A β lab X lo hi u F p - part A β lab X lo hi u D p + tail' A β lab X lo hi ε N u p := by
    obtain ⟨l,μ,ρ⟩ := p
    have key (g : ℕ → ℝ) : (∑ j ∈ range u, if (lo l ≤ j ∧ j < hi l) ∧ lab j = μ ∧ ¬ Stop lab j then
        g j else 0) = ∑ j ∈ Ico (a (l,μ)) (c (l,μ)), g j := by
      rw [← sum_filter]
      refine sum_congr (ext fun j => ?_) fun _ _ => rfl
      rw [mem_filter, mem_range, mem_Ico, ← hPi (l,μ) j]
      exact and_comm
    have hmid : mid (l,μ,ρ) = ∑ j ∈ Ico (a (l,μ)) (c (l,μ)),
        ((gate A β j - gate A β (j+1)) *ᵥ (M (j+1) *ᵥ X.col l)) ρ := by
      simp only [mid]
      rw [← sum_filter]
      refine sum_congr (ext fun j => ?_) fun _ _ => rfl
      rw [mem_filter, mem_range, mem_Ico, ← hPi (l,μ) j]
      exact ⟨fun h => h.2, fun h => ⟨h.2.trans_le hu, h⟩⟩
    have hrun : run A β lab X lo hi ε N u (l,μ,ρ) = ∑ j ∈ Ico (a (l,μ)) (c (l,μ)),
        (gate A β j *ᵥ (N j *ᵥ X.col l)) ρ * ε j + tail' A β lab X lo hi ε N u (l,μ,ρ) := by
      rw [← key, tail', run, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases h2 : Stop lab j <;> by_cases h3 : (lo l ≤ j ∧ j < hi l) ∧ lab j = μ <;>
        simp_all
    rw [hrun, hmid]
    simp only [part]
    rw [key, key]
    congr 1
    by_cases hlt : a (l,μ) < c (l,μ)
    · have hal := (hPi (l,μ) (a (l,μ))).mpr ⟨le_rfl,hlt⟩
      have h2 := congrFun (abel (β := β) h (X.col l) (hac (l,μ))
        ((hf.late l (hal.1.1.1.trans_lt hal.1.1.2)).trans hal.1.1.1) (hcK (l,μ))) ρ
      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply] at h2
      simp only [ends, ite_eq_left hlt]
      rw [← h2]
      exact sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    · simp [ends, hlt, Ico_eq_empty hlt]
  -- the end points
  have hends (d : J × Λ → ℕ) (hd : ∀ p, a p < c p → a p ≤ d p ∧ d p ≤ c p) :
      ∑ p, ends d p ^ 2 ≤ n * (β * ∑ l, X.col l ⬝ᵥ L *ᵥ X.col l) := by
    have h2 (l : J) (μ : Λ) : ∑ ρ, ends d (l,μ,ρ) ^ 2 ≤
        if μ ∈ (range K).image lab then β * (X.col l ⬝ᵥ L *ᵥ X.col l) else 0 := by
      have h0 := mul_nonneg hβ.le (h.pos (X.col l))
      by_cases hlt : a (l,μ) < c (l,μ)
      · have hal := (hPi (l,μ) (a (l,μ))).mpr ⟨le_rfl,hlt⟩
        have hcl := (hPi (l,μ) (c (l,μ) - 1)).mpr ⟨by omega, by omega⟩
        have h3 : μ ∈ (range K).image lab :=
          mem_image.mpr ⟨a (l,μ), mem_range.mpr (hal.2.trans_le hu), hal.1.2.1⟩
        rw [ite_eq_left h3]
        simp only [ends, ite_eq_left hlt]
        have h4 := hd _ hlt
        have h5 := hcK (l,μ)
        refine gate_bound h.symm hβ (h.pos _) fun y => h.dom _ (by omega) y _ fun a' ha' => ?_
        by_contra h6
        have h7 := hf.alive l a' (hal.1.1.1.trans_lt hal.1.1.2) h6
        have h8 : c (l,μ) - 1 < hi l := hcl.1.1.2
        omega
      · simp only [ends, ite_eq_right hlt, zero_pow two_ne_zero, sum_const_zero]
        split_ifs
        · exact h0
        · exact le_rfl
    rw [sum_triple]
    refine (sum_le_sum fun l _ => sum_le_sum fun μ _ => h2 l μ).trans ?_
    simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    rw [← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
      (mul_nonneg hβ.le (sum_nonneg fun l _ => h.pos _))
  have h2 := hends c fun p hp => ⟨hp.le, le_rfl⟩
  have h3 := hends a fun p hp => ⟨le_rfl, hp.le⟩
  have h4 : ∑ p, mid p ^ 2 ≤ b * (√(#(losses A β K) : ℝ) * √(total E)) := by
    refine le_trans (le_of_eq ?_) (change_le h hβ hf.op hf.nonneg P
      (fun l j μ μ' h1 h2 => h1.1.2.1.symm.trans h2.1.2.1) fun p j hj => hj.2.trans_le hu)
    rw [sum_triple, Fintype.sum_prod_type]
  have h6 : ∑ p, run A β lab X lo hi ε N u p ^ 2 ≤ ∑ p, 6 * (ends c p ^ 2 + ends a p ^ 2 +
      mid p ^ 2 + part A β lab X lo hi u F p ^ 2 + part A β lab X lo hi u D p ^ 2 +
        tail' A β lab X lo hi ε N u p ^ 2) := sum_le_sum fun p _ => by
    rw [h1 p]
    exact six_sq _ _ _ _ _ _
  refine h6.trans ?_
  simp only [← mul_sum, sum_add_distrib]
  linarith

theorem path_bound (h : Rows σ K N M F D A ε e L E S) (hf : Family σ K e X lo hi b r)
    (hβ : 0 < β) (hlab : Fibered lab) {u : ℕ} (hu : u ≤ K) [DecidableEq Λ] {n : ℕ}
    (hn : #((range K).image lab) ≤ n) (hS : 0 ≤ S) {tF tD : ℝ}
    (hF : ∑ p, part A β lab X lo hi u F p ^ 2 ≤ tF)
    (hD : ∑ p, part A β lab X lo hi u D p ^ 2 ≤ tD) :
    ∑ p, run A β lab X lo hi ε N u p ^ 2 ≤ 6 * (2 * (n * (β * ∑ l, X.col l ⬝ᵥ L *ᵥ X.col l)) +
      b * (√(#(losses A β K) : ℝ) * √(total E)) + tF + tD + 9/4 * (n * (b * S))) := by
  exact path_bound_of_tail h hf hβ hlab hu hn
    (tail_le h hβ hf.op hf.nonneg hlab hu hn hS) hF hD

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
