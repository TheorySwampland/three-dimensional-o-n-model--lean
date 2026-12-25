module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Result

/-! The second and third cumulants of a walk along one record as a flow, with the replies
split into the gain at the observed site and the reply to the drift. slow/triangle.md (2),
positive/change.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record Known sign Same)

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}

omit [MeasurableSpace Ω] in
theorem kernel_equiv {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty I]
    (e : I ≃ J) (E : (Ω → ℝ) → ℝ) (f : J → Ω → ℝ) : kernel E (f ∘ e) = kernel E f := by
  have h := kernel_sub e.toEmbedding E f
  rw [map_univ_equiv] at h
  exact h.symm

/-- The reply to the drift at the sites of a table. -/
def driftAt {n : ℕ} (T : Walk μ K) (Q : V → Ω → ℝ) (v : Fin K → Record K → Ω → ℝ) (k : Fin K)
    (ξ : Record K) (x : Fin n → V) : ℝ := reply (T.mean k.val ξ) (v k ξ) fun i => Q (x i)

/-- The reply is the cumulant with the observed site in front times the gain, plus the reply to
the drift. -/
theorem replyAt_split {n : ℕ} [NeZero n] {T : Walk μ K} {Q : V → Ω → ℝ}
    {v : Fin K → Record K → Ω → ℝ} {k : Fin K} {ξ : Record K} {γ : ℝ} {a : V}
    (hQ : ∀ x, Walk.Tame μ (Q x)) (hv : Walk.Tame μ (v k ξ)) (hm : T.mass k.val ξ ≠ 0)
    (hs : ∀ ω, T.signal k ξ ω = γ * Q a ω + v k ξ ω) (x : Fin n → V) :
    replyAt T Q k ξ x = γ * cumulantAt T Q k.val ξ (Fin.cons a x) + driftAt T Q v k ξ x := by
  have : Nonempty (Fin n) := ⟨0⟩
  let f : Option (Fin n) → Ω → ℝ := fun i => Q (i.elim a x)
  have h1 := reply_split (T := T) (k := k) (ξ := ξ) (f := f) (v := v k ξ) (γ := γ)
    (fun i => hQ _) hv hm hs
  have h2 : cumulantAt T Q k.val ξ (Fin.cons a x) = kernel (T.mean k.val ξ) f := by
    have h3 := kernel_equiv (finSuccEquiv n) (T.mean k.val ξ) f
    rw [← h3, cumulantAt]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [f]
    · simp [f]
  rw [h2]
  exact h1

/-- The steps before `τ` are regular along a record. -/
def Good (T : Walk μ K) (ξ : Record K) (τ : ℕ) : Prop :=
  ∀ k : Fin K, k.val < τ → T.mass k.val ξ ≠ 0 ∧ T.mass (k.val+1) ξ ≠ 0 ∧ |T.drift k ξ| ≤ 1/2

/-- A quantity of a step which is set to zero from the time `τ` on. -/
def upTo (τ : ℕ) (k : Fin K) (a : ℝ) : ℝ := if k.val < τ then a else 0

theorem upTo_of_lt {τ : ℕ} {k : Fin K} (h : k.val < τ) (a : ℝ) : upTo τ k a = a := ite_eq_left h

theorem upTo_of_ge {τ : ℕ} {k : Fin K} (h : ¬k.val < τ) (a : ℝ) : upTo τ k a = 0 := ite_eq_right h

/-- The third cumulants at three sites. -/
def thirdAt (T : Walk μ K) (Q : V → Ω → ℝ) (k : ℕ) (ξ : Record K) (x y z : V) : ℝ :=
  cumulantAt T Q k ξ ![x,y,z]

/-- The cumulants of a walk along a record. -/
def flow (T : Walk μ K) (Q : V → Ω → ℝ) (ξ : Record K) (τ : ℕ) (hτ : τ ≤ K)
    (hQ : ∀ x, Walk.Tame μ (Q x)) (h : Good T ξ τ) : Flow V K where
  two k x y := cumulantAt T Q k ξ ![x,y]
  three k x y z := thirdAt T Q k ξ x y z
  first k x := upTo τ k (replyAt T Q k ξ ![x])
  second k x y := upTo τ k (replyAt T Q k ξ ![x,y])
  third k x y z := upTo τ k (replyAt T Q k ξ ![x,y,z])
  θ k := upTo τ k (T.strength k ξ)
  τ := τ
  τ_le := hτ
  two_succ k hk x y := by
    simp only [upTo_of_lt hk]
    exact second_succ hQ (h k hk).1 (h k hk).2.1 (by linarith [(h k hk).2.2]) x y
  three_succ k hk x y z := by
    simp only [upTo_of_lt hk]
    exact third_succ hQ (h k hk).1 (h k hk).2.1 (by linarith [(h k hk).2.2]) x y z

theorem flow_second {T : Walk μ K} {Q : V → Ω → ℝ} {ξ : Record K} {τ : ℕ} (hτ : τ ≤ K)
    (hQ : ∀ x, Walk.Tame μ (Q x)) (h : Good T ξ τ) (k : Fin K) (x y : V) :
    (flow T Q ξ τ hτ hQ h).second k x y = upTo τ k (replyAt T Q k ξ ![x,y]) := rfl

set_option maxRecDepth 4000 in
theorem flow_three {T : Walk μ K} {Q : V → Ω → ℝ} {ξ : Record K} {τ : ℕ} (hτ : τ ≤ K)
    (hQ : ∀ x, Walk.Tame μ (Q x)) (h : Good T ξ τ) (k : ℕ) (x y z : V) :
    (flow T Q ξ τ hτ hQ h).three k x y z = thirdAt T Q k ξ x y z := rfl

theorem strength_le {T : Walk μ K} {k : Fin K} {ξ : Record K} (h : |T.drift k ξ| ≤ 1/2) :
    |T.strength k ξ| ≤ 2 := by
  have hy : sign (ξ k) ^ 2 = 1 := by rw [sq, Report.sign_mul_self]
  exact kick_le hy h

/-- The split of a reply for a step before `τ`, and zero afterwards. -/
theorem upTo_split {n : ℕ} [NeZero n] {T : Walk μ K} {Q : V → Ω → ℝ}
    {v : Fin K → Record K → Ω → ℝ} {ξ : Record K} {γ : Fin K → ℝ} {a : Fin K → V} {τ : ℕ}
    (hQ : ∀ x, Walk.Tame μ (Q x)) (hv : ∀ k, Walk.Tame μ (v k ξ)) (h : Good T ξ τ)
    (hs : ∀ k ω, T.signal k ξ ω = γ k * Q (a k) ω + v k ξ ω) (k : Fin K) (x : Fin n → V) :
    upTo τ k (replyAt T Q k ξ x) = upTo τ k (γ k) * cumulantAt T Q k.val ξ (Fin.cons (a k) x) +
      upTo τ k (driftAt T Q v k ξ x) := by
  by_cases hk : k.val < τ
  · simp only [upTo_of_lt hk]
    exact replyAt_split hQ (hv k) (h k hk).1 (hs k) x
  · simp only [upTo_of_ge hk, zero_mul, add_zero]

/-- The flow of a walk whose signals are small gains times the readings of the observed sites
plus a drift. -/
theorem flow_observed [Fintype V] [DecidableEq V] {m : ℕ} {T : Walk μ K} {Q : V → Ω → ℝ} {ξ : Record K}
    {τ : ℕ} (hτ : τ ≤ K) (hQ : ∀ x, Walk.Tame μ (Q x)) (h : Good T ξ τ)
    (step : V × Fin m ≃ Fin K) (start : V → Fin m → ℕ) (hS : Sweep step start) {N : ℕ}
    (hN : ∀ x u, (step (x,u)).val < start x u + N) {γ : Fin K → ℝ}
    {v : Fin K → Record K → Ω → ℝ} (hv : ∀ k, Walk.Tame μ (v k ξ))
    (hs : ∀ k ω, T.signal k ξ ω = γ k * Q (step.symm k).1 ω + v k ξ ω) {l : ℝ} (hl : 0 ≤ l)
    (hg : ∀ k, γ k ^ 2 ≤ l / m) :
    Observed (flow T Q ξ τ hτ hQ h) step start (fun k => upTo τ k (γ k))
      (fun k x => upTo τ k (driftAt T Q v k ξ ![x]))
      (fun k x y => upTo τ k (driftAt T Q v k ξ ![x,y])) (4*l) N := by
  have h1 (k : Fin K) : |upTo τ k (T.strength k ξ)| ≤ 2 := by
    by_cases hk : k.val < τ
    · rw [upTo_of_lt hk]; exact strength_le (h k hk).2.2
    · rw [upTo_of_ge hk, abs_zero]; norm_num
  have h2 (k : Fin K) : (upTo τ k (γ k))^2 ≤ l/m := by
    by_cases hk : k.val < τ
    · rw [upTo_of_lt hk]; exact hg k
    · rw [upTo_of_ge hk, zero_pow two_ne_zero]; exact div_nonneg hl (Nat.cast_nonneg m)
  refine ⟨hS, hN, by linarith, fun k => ?_, h1, fun k x => ?_, fun k x y => ?_⟩
  · have h3 := pow_le_pow_left₀ (abs_nonneg _) (h1 k) 2
    rw [sq_abs] at h3
    change (upTo τ k (T.strength k ξ) * upTo τ k (γ k))^2 ≤ _
    rw [mul_pow, mul_div_assoc]
    refine (mul_le_mul h3 (h2 k) (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · have h4 := upTo_split (n := 1) (a := fun k => (step.symm k).1) hQ hv h hs k ![x]
    have h5 : (Fin.cons (step.symm k).1 ![x] : Fin 2 → V) = ![(step.symm k).1,x] := rfl
    rw [h5] at h4
    exact h4
  · have h4 := upTo_split (n := 2) (a := fun k => (step.symm k).1) hQ hv h hs k ![x,y]
    have h5 : (Fin.cons (step.symm k).1 ![x,y] : Fin 3 → V) = ![(step.symm k).1,x,y] := by
      funext i; fin_cases i <;> rfl
    rw [h5] at h4
    rw [flow_second, flow_three, thirdAt]
    exact h4

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
