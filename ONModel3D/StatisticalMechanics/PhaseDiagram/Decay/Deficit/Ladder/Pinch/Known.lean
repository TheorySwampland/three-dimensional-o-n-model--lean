module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pinch.Split
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Family
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut.Drift

/-! Predictability of both matrices in each split of positive/pinch.md (6)–(8).
The static innovation in a row only uses reports strictly before the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Matrix Finset Schatten MeasureTheory
open Report (Record Same Known)

namespace Cut

variable {Ω O n : Type} [Fintype Ω] [Fintype O] {T : Schatten.Tree Ω} {K : ℕ} {time : O → ℕ}
  {X Y : Ω → Matrix O n ℝ}

omit [Fintype O] in
theorem adapted_of_known (h : ∀ o, time o < K → ∀ a, T.Known (time o) fun ω => X ω o a) :
    Adapted T K time X := by
  intro j hj ω ω' hs
  refine Matrix.ext fun o a => ?_
  simp only [Insert.within, of_apply, mem_range]
  split_ifs with h1
  · exact h o ((Nat.lt_succ_iff.mp h1).trans_lt hj) a ω ω' (T.anti (Nat.lt_succ_iff.mp h1) hs)
  · rfl

omit [Fintype O] in
theorem Adapted.sub (h : Adapted T K time X) (h' : Adapted T K time Y) :
    Adapted T K time fun ω => X ω - Y ω := by
  have h1 (A B : Matrix O n ℝ) (J : Finset ℕ) : Insert.within time J (A - B) =
      Insert.within time J A - Insert.within time J B := by
    ext o a
    simp only [Insert.within, of_apply, Matrix.sub_apply]
    split_ifs <;> simp
  intro j hj ω ω' hs
  simp only [h1, h j hj ω ω' hs, h' j hj ω ω' hs]

omit [Fintype O] in
theorem Adapted.keep (h : Adapted T K time X) (P : O → n → Prop) :
    Adapted T K time fun ω => Low.keep P (X ω) := by
  have h1 (A : Matrix O n ℝ) (J : Finset ℕ) : Insert.within time J (Low.keep P A) =
      Low.keep P (Insert.within time J A) := by
    ext o a
    simp only [Insert.within, Low.keep, of_apply]
    split_ifs <;> rfl
  intro j hj ω ω' hs
  simp only [h1, h j hj ω ω' hs]

end Cut

namespace Low.Stop

variable {Ω V n : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m : ℕ} {T : Walk μ K}
  (S : Stop T) {Q : V → Ω → ℝ} (hQ : ∀ x, Walk.Tame μ (Q x))
  {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
  {γ θ : Record K → Fin K → ℝ}

theorem strength_known (j : Fin K) : Known (j.val+1) (T.strength j) := fun ξ ξ' h => by
  rw [Walk.strength, Walk.strength, h j (Nat.lt_succ_self _),
    drift_known T j ξ ξ' (h.mono (Nat.le_succ _))]

theorem initialPhase_eq (hS : Sweep step start)
    (hγ : ∀ k : Fin K, Known k.val fun ξ => γ ξ k)
    {ξ ξ' : Record K} (x : V) (u : Fin m) (y : V) (h : Same (step (x,u)).val ξ ξ')
    (hl : (step (x,u)).val < S.time ξ) :
    initialPhase (S.path hQ ξ) step start (γ ξ) u x y =
      initialPhase (S.path hQ ξ') step start (γ ξ') u x y := by
  let k := step (x,u)
  have hl' : k.val < S.time ξ' := (Eq.to_iff (S.known k.val ξ ξ' h)).mp hl
  have ht : min (start x u) (start y u) ≤ k.val := (min_le_left _ _).trans (hS.before x u)
  have h0 := mean_known T (h.mono (Nat.zero_le _))
  simp only [initialPhase, Flow.frozenTwo, of_apply, Flow.still, path, flow, thirdAt, cumulantAt,
    h0, min_eq_left (ht.trans hl.le), min_eq_left (ht.trans hl'.le)]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
  have hj' := (mem_filter.mp hj).2.trans_le ht
  rw [upTo_of_lt (hj'.trans hl), upTo_of_lt (hj'.trans hl'),
    strength_known j ξ ξ' (h.mono hj')]
  simp only [hγ j ξ ξ' (h.mono hj'.le)]

theorem adapted_staticOne (hS : Sweep step start)
    (hγ : ∀ k : Fin K, Known k.val fun ξ => γ ξ k)
    (hθ : ∀ k : Fin K, Known k.val fun ξ => θ ξ k) (e : n → ℕ) (c : n → ℝ) (p : n → V) :
    Cut.Adapted S.chance.tree K Fin.val fun ξ =>
      staticOne (S.path hQ ξ) step start (γ ξ) (θ ξ) e c p := by
  refine Cut.adapted_of_known fun k _ a ξ ξ' h => ?_
  obtain ⟨⟨x,u⟩,rfl⟩ := step.surjective k
  have h1 : (step (x,u)).val < S.time ξ ↔ (step (x,u)).val < S.time ξ' :=
    Eq.to_iff (S.known _ ξ ξ' h)
  have h2 (ξ : Record K) : (S.path hQ ξ).τ = S.time ξ := rfl
  simp only [staticOne, phaseRows, of_apply, h2, ← h1, Equiv.symm_apply_apply]
  split_ifs with h3
  · rw [S.initialPhase_eq hQ hS hγ x u (p a) h h3.2]
    simp only [hγ (step (x,u)) ξ ξ' h, hθ (step (x,u)) ξ ξ' h]
  · rfl

theorem adapted_staticTwo (step : V × Fin m ≃ Fin K)
    (hγ : ∀ k : Fin K, Known k.val fun ξ => γ ξ k)
    (hθ : ∀ k : Fin K, Known k.val fun ξ => θ ξ k) (e : n → ℕ) (c : n → ℝ) (p : n → V × V) :
    Cut.Adapted S.chance.tree K Fin.val fun ξ =>
      staticTwo (S.path hQ ξ) step (γ ξ) (θ ξ) e c p := by
  refine Cut.adapted_of_known fun k _ a ξ ξ' h => ?_
  have h0 := mean_known T (Report.Same.mono (Nat.zero_le _) h)
  simp only [staticTwo, phaseRows, of_apply, initThree, path, flow, thirdAt, cumulantAt, h0,
    S.known _ ξ ξ' h, hγ k ξ ξ' h, hθ k ξ ξ' h]
  rfl

theorem adapted_restOne (hS : Sweep step start)
    (hγ : ∀ k : Fin K, Known k.val fun ξ => γ ξ k)
    (hθ : ∀ k : Fin K, Known k.val fun ξ => θ ξ k) (e : n → ℕ) (c : n → ℝ) (p : n → V) :
    Cut.Adapted S.chance.tree K Fin.val fun ξ =>
      restOne (S.path hQ ξ) step start (γ ξ) (θ ξ) e c p := by
  refine Cut.Adapted.sub (X := fun ξ => answers (S.time ξ) (θ ξ) e c p (S.path hQ ξ).first)
    ?_ (S.adapted_staticOne hQ hS hγ hθ e c p)
  refine Cut.adapted_of_known fun k _ a ξ ξ' h => ?_
  simp only [answers, of_apply, path, flow, upTo, S.known _ ξ ξ' h, hθ k ξ ξ' h,
    replyAt_known T Q k ![p a] ξ ξ' h]

theorem adapted_restTwo (step : V × Fin m ≃ Fin K)
    (hγ : ∀ k : Fin K, Known k.val fun ξ => γ ξ k)
    (hθ : ∀ k : Fin K, Known k.val fun ξ => θ ξ k) (e : n → ℕ) (c : n → ℝ) (p : n → V × V) :
    Cut.Adapted S.chance.tree K Fin.val fun ξ =>
      restTwo (S.path hQ ξ) step (γ ξ) (θ ξ) e c p := by
  refine Cut.Adapted.sub (X := fun ξ => answers (S.time ξ) (θ ξ) e c p
    fun k y => (S.path hQ ξ).second k y.1 y.2) ?_ (S.adapted_staticTwo hQ step hγ hθ e c p)
  refine Cut.adapted_of_known fun k _ a ξ ξ' h => ?_
  simp only [answers, of_apply, path, flow, upTo, S.known _ ξ ξ' h, hθ k ξ ξ' h,
    replyAt_known T Q k ![(p a).1,(p a).2] ξ ξ' h]

end Low.Stop

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
