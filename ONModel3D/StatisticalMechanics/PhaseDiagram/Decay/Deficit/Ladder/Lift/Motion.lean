module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Static
import Mathlib.Tactic.FinCases

/-! Window symmetry and Hilbert–Schmidt estimates for the moving pieces of the actual
observation coefficients. See positive/pinch.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Stop

open Matrix Finset Schatten MeasureTheory
open Report (Record Known)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
  (Slot sheet unary binary sites deadline fraction test restrict MarkedColumns)

variable {V Ω : Type} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω}
  {K m R N : ℕ} {T : Walk μ K} (S : Stop T) {Q : V → Ω → ℝ}
  (hQ : ∀ x, Walk.Tame μ (Q x)) (step : V × Fin m ≃ Fin K) (start : V → Fin m → ℕ)
  (g : Record K → Fin K → ℝ) (site : Fin K → V)

omit [Fintype V] in
theorem marked_reported (Q : V → Ω → ℝ) (m d : ℕ) [NeZero d] (ξ : Record K) :
    MarkedColumns fun I => sheet site m I (S.reported Q d ξ) := by
  refine Lift.marked_sheet site m fun j z a => ?_
  exact congrArg (upTo (S.time ξ) j) (replyAt_equiv T Q j ξ (Equiv.swap 0 a) fun _ => rfl)

omit [Fintype V] in
theorem marked_frozenOne (ξ : Record K) :
    MarkedColumns fun I => S.frozenOne hQ step start g site I ξ := by
  refine Lift.marked_phase site step (S.time ξ) (fun j => 1 * g ξ j) (unary V) id
    (initialPhase (S.path hQ ξ) step start (g ξ)) (fun _ => rfl) ?_
  intro _ _ _ a
  rw [Subsingleton.elim a (0 : Fin 1),Equiv.swap_self]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem initThree_binary {F : Flow V K} (h : F.Symmetric) (y : V) (x : Fin 2 → V) (a : Fin 2) :
    initThree F y (binary V (x ∘ Equiv.swap 0 a)) = initThree F y (binary V x) := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · rw [Equiv.swap_self]; rfl
  · change F.three 0 y (x (Equiv.swap 0 1 0)) (x (Equiv.swap 0 1 1)) = F.three 0 y (x 0) (x 1)
    rw [Equiv.swap_apply_left,Equiv.swap_apply_right]
    exact h.last 0 y (x 1) (x 0)

omit [Fintype V] in
theorem marked_frozenTwo (ξ : Record K) :
    MarkedColumns fun I => S.frozenTwo hQ step g site I ξ := by
  refine Lift.marked_phase site step (S.time ξ) (fun j => 1 * g ξ j) (binary V) Prod.fst
    (fun _ => initThree (S.path hQ ξ)) (fun _ => rfl) ?_
  exact fun _ => initThree_binary (F := S.path hQ ξ) (flow_symmetric T Q ξ (S.le ξ) hQ (S.good ξ))

omit [Fintype V] in
theorem marked_movingOne (ξ : Record K) :
    MarkedColumns fun I => S.movingOne hQ step start g site I ξ := by
  have h (I) := (add_sub_cancel_left (S.frozenOne hQ step start g site I ξ)
    (S.movingOne hQ step start g site I ξ)).symm
  simp only [← sheet_one] at h
  rw [funext h]
  exact (S.marked_reported site Q m 1 ξ).sub (S.marked_frozenOne hQ step start g site ξ)

omit [Fintype V] in
theorem marked_movingTwo (ξ : Record K) :
    MarkedColumns fun I => S.movingTwo hQ step g site I ξ := by
  have h (I) := (add_sub_cancel_left (S.frozenTwo hQ step g site I ξ)
    (S.movingTwo hQ step g site I ξ)).symm
  simp only [← sheet_two] at h
  rw [funext h]
  exact (S.marked_reported site Q m 2 ξ).sub (S.marked_frozenTwo hQ step g site ξ)

variable {step start g site} {H : V → Fin (R+1)} {l : ℝ} {ξ : Record K}
  {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ}

theorem movingOne_le (ho : Cut.Ordered step H) (hs : ∀ x u, site (step (x,u)) = x)
    (hm : ∀ x y u, H x ≤ H y → start x u ≤ start y u)
    (h : Observed (S.path hQ ξ) step start (g ξ) δ₁ δ₂ l N)
    (hw : ∀ k, g ξ k ^ 2 ≤ l/m) (I : Option (Set V)) :
    norm 2 (S.movingOne hQ step start g site I ξ) ≤
      √l * gapRest (S.path hQ ξ) (g ξ) (fun k => (step.symm k).1) start (test I) +
        errOne (S.path hQ ξ) m δ₁ l N (test I) := by
  refine restOne_le (θ := fun _ => 1) h (by simpa) (by norm_num)
    (deadline site m) (fraction site m) (unary V ∘ sites) (Lift.sum_chart site m (unary V))
    (fun x u z hz => ?_) (test I)
  exact Lift.start_le hs ho hm hz 0

theorem movingTwo_le (ho : Cut.Ordered step H) (hs : ∀ x u, site (step (x,u)) = x)
    (hm : ∀ x y u, H x ≤ H y → start x u ≤ start y u)
    (h : Observed (S.path hQ ξ) step start (g ξ) δ₁ δ₂ l N)
    (hw : ∀ k, g ξ k ^ 2 ≤ l/m) (I : Option (Set V)) :
    norm 2 (S.movingTwo hQ step g site I ξ) ≤
      √l * gapThree (S.path hQ ξ) start (test I) + errTwo (S.path hQ ξ) m δ₂ l N (test I) := by
  have hF := flow_symmetric T Q ξ (S.le ξ) hQ (S.good ξ)
  refine restTwo_le (θ := fun _ => 1) h hF (by simpa) (by norm_num)
    (deadline site m) (fraction site m) (binary V ∘ sites) (Lift.sum_chart site m (binary V))
    (fun x u z hz => ?_) (test I)
  exact ⟨Lift.start_le hs ho hm hz 0,Lift.start_le hs ho hm hz 1⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Stop
end
