module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Path
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Second
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Chance
import Mathlib.Tactic.FieldSimp

/-! The cumulants of a walk up to a stopping time as a family of paths on the tree of the
stopped law, so that the low orders apply. positive/single.md, the sections on the common stop
and on the second and the third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record Known Same sign)

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}

/-- A stopping time before which the drift of the reports stays small. -/
structure Stop (T : Walk μ K) where
  time : Record K → ℕ
  le : ∀ ξ, time ξ ≤ K
  known : ∀ k, Known k fun ξ => k < time ξ
  small : ∀ ξ (k : Fin K), k.val < time ξ → |T.drift k ξ| ≤ 1/2
  start : ∀ ξ, T.mass 0 ξ ≠ 0

theorem mean_known (T : Walk μ K) {k : ℕ} {ξ ξ' : Record K} (h : Same k ξ ξ') :
    T.mean k ξ = T.mean k ξ' := by
  have h1 : T.density k ξ = T.density k ξ' := funext fun ω => T.density_known k ω ξ ξ' h
  funext F
  simp only [Walk.mean, Walk.mass, h1]

theorem signal_known (T : Walk μ K) {k : Fin K} {ξ ξ' : Record K} (h : Same k.val ξ ξ') :
    T.signal k ξ = T.signal k ξ' := funext fun ω => T.signal_known k ω ξ ξ' h

theorem drift_known (T : Walk μ K) (k : Fin K) : Known k.val (T.drift k) := fun ξ ξ' h => by
  rw [Walk.drift, Walk.drift, mean_known T h, signal_known T h]

theorem replyAt_known {n : ℕ} (T : Walk μ K) (Q : V → Ω → ℝ) (k : Fin K) (x : Fin n → V) :
    Known k.val fun ξ => replyAt T Q k ξ x := fun ξ ξ' h => by
  simp only [replyAt, mean_known T h, signal_known T h]

omit [MeasurableSpace Ω] in
theorem reply_equiv {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (E : (Ω → ℝ) → ℝ) (r : Ω → ℝ) (f : J → Ω → ℝ) :
    reply E r (f ∘ e) = reply E r f := by
  have h := reply_sub e.toEmbedding E r f
  rw [map_univ_equiv] at h
  exact h.symm

theorem cumulantAt_equiv {n : ℕ} [NeZero n] (T : Walk μ K) (Q : V → Ω → ℝ) (k : ℕ) (ξ : Record K)
    (e : Fin n ≃ Fin n) {x x' : Fin n → V} (h : ∀ i, x (e i) = x' i) :
    cumulantAt T Q k ξ x' = cumulantAt T Q k ξ x := by
  have h1 := kernel_equiv e (T.mean k ξ) fun i => Q (x i)
  rw [cumulantAt, cumulantAt, ← h1]
  congr 1
  funext i
  simp only [Function.comp_apply, h i]

theorem replyAt_equiv {n : ℕ} (T : Walk μ K) (Q : V → Ω → ℝ) (k : Fin K) (ξ : Record K)
    (e : Fin n ≃ Fin n) {x x' : Fin n → V} (h : ∀ i, x (e i) = x' i) :
    replyAt T Q k ξ x' = replyAt T Q k ξ x := by
  have h1 := reply_equiv e (T.mean k.val ξ) (T.signal k ξ) fun i => Q (x i)
  rw [replyAt, replyAt, ← h1]
  congr 1
  funext i
  simp only [Function.comp_apply, h i]

theorem driftAt_equiv {n : ℕ} (T : Walk μ K) (Q : V → Ω → ℝ) (v : Fin K → Record K → Ω → ℝ)
    (k : Fin K) (ξ : Record K) (e : Fin n ≃ Fin n) {x x' : Fin n → V} (h : ∀ i, x (e i) = x' i) :
    driftAt T Q v k ξ x' = driftAt T Q v k ξ x := by
  have h1 := reply_equiv e (T.mean k.val ξ) (v k ξ) fun i => Q (x i)
  rw [driftAt, driftAt, ← h1]
  congr 1
  funext i
  simp only [Function.comp_apply, h i]

theorem pair_two (T : Walk μ K) (Q : V → Ω → ℝ) (k : ℕ) (ξ : Record K) (x y : V) :
    cumulantAt T Q k ξ ![x,y] = cumulantAt T Q k ξ ![y,x] :=
  cumulantAt_equiv T Q k ξ (Equiv.swap (0 : Fin 2) 1) (x := ![y,x]) (x' := ![x,y])
    fun i => by fin_cases i <;> rfl

theorem pair_reply (T : Walk μ K) (Q : V → Ω → ℝ) (k : Fin K) (ξ : Record K) (x y : V) :
    replyAt T Q k ξ ![x,y] = replyAt T Q k ξ ![y,x] :=
  replyAt_equiv T Q k ξ (Equiv.swap (0 : Fin 2) 1) (x := ![y,x]) (x' := ![x,y])
    fun i => by fin_cases i <;> rfl

theorem pair_drift (T : Walk μ K) (Q : V → Ω → ℝ) (v : Fin K → Record K → Ω → ℝ) (k : Fin K)
    (ξ : Record K) (x y : V) : driftAt T Q v k ξ ![x,y] = driftAt T Q v k ξ ![y,x] :=
  driftAt_equiv T Q v k ξ (Equiv.swap (0 : Fin 2) 1) (x := ![y,x]) (x' := ![x,y])
    fun i => by fin_cases i <;> rfl

theorem third_swap (T : Walk μ K) (Q : V → Ω → ℝ) (k : ℕ) (ξ : Record K) (x y z : V) :
    thirdAt T Q k ξ x y z = thirdAt T Q k ξ y x z :=
  cumulantAt_equiv T Q k ξ (Equiv.swap (0 : Fin 3) 1) (x := ![y,x,z]) (x' := ![x,y,z])
    fun i => by fin_cases i <;> rfl

theorem third_last (T : Walk μ K) (Q : V → Ω → ℝ) (k : ℕ) (ξ : Record K) (x y z : V) :
    thirdAt T Q k ξ x y z = thirdAt T Q k ξ x z y :=
  cumulantAt_equiv T Q k ξ (Equiv.swap (1 : Fin 3) 2) (x := ![x,z,y]) (x' := ![x,y,z])
    fun i => by fin_cases i <;> rfl

theorem flow_symmetric (T : Walk μ K) (Q : V → Ω → ℝ) (ξ : Record K) {τ : ℕ} (hτ : τ ≤ K)
    (hQ : ∀ x, Walk.Tame μ (Q x)) (h : Good T ξ τ) : (flow T Q ξ τ hτ hQ h).Symmetric where
  two k x y := pair_two T Q k ξ x y
  swap k x y z := by rw [flow_three, flow_three]; exact third_swap T Q k ξ x y z
  last k x y z := by rw [flow_three, flow_three]; exact third_last T Q k ξ x y z
  second k x y := by rw [flow_second, flow_second, pair_reply]

namespace Stop

variable {T : Walk μ K} (S : Stop T) {ξ : Record K}

/-- The law of the reports, whose drift is set to zero from the stopping time on. -/
def chance : Chance K where
  drift k ξ := upTo (S.time ξ) k (T.drift k ξ)
  known k ξ ξ' h := by
    have h1 : (k.val < S.time ξ) = (k.val < S.time ξ') := S.known k.val ξ ξ' h
    simp only [upTo, h1, drift_known T k ξ ξ' h]
  small k ξ := by
    by_cases h : k.val < S.time ξ
    · rw [upTo_of_lt h]; exact S.small ξ k h
    · rw [upTo_of_ge h, abs_zero]; norm_num

/-- Up to the stopping time the law is the law of the walk. -/
theorem mass_eq {k : ℕ} (hk : k ≤ S.time ξ) :
    T.mass k ξ = T.mass 0 ξ * (2^k * S.chance.path k ξ) := by
  induction k with
  | zero => simp [Chance.path]
  | succ k ih =>
    have hk' : k < K := (Nat.lt_of_succ_le hk).trans_le (S.le ξ)
    have h1 := ih (Nat.le_of_succ_le hk)
    have h2 : T.mass k ξ ≠ 0 := by
      rw [h1]
      exact mul_ne_zero (S.start ξ) (mul_pos (by positivity) (S.chance.path_pos k ξ)).ne'
    have h3 := T.mass_succ ⟨k,hk'⟩ h2
    have h4 := S.chance.path_succ ⟨k,hk'⟩ ξ
    have h5 : S.chance.drift ⟨k,hk'⟩ ξ = T.drift ⟨k,hk'⟩ ξ := upTo_of_lt (Nat.lt_of_succ_le hk) _
    rw [h5] at h4
    change T.mass (k+1) ξ = _ at h3
    change S.chance.path (k+1) ξ = _ at h4
    rw [h3, h4, h1, pow_succ]
    ring

theorem mass_ne {k : ℕ} (hk : k ≤ S.time ξ) : T.mass k ξ ≠ 0 := by
  rw [S.mass_eq hk]
  exact mul_ne_zero (S.start ξ) (mul_pos (by positivity) (S.chance.path_pos k ξ)).ne'

theorem good (ξ : Record K) : Good T ξ (S.time ξ) := fun k hk =>
  ⟨S.mass_ne hk.le, S.mass_ne hk, S.small ξ k hk⟩

end Stop

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
