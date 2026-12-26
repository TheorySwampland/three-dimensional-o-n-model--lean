module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Deadline
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pinch.Split

/-! For the actual lift only slots before their own endpoints can contribute. The
perturbation is retained just on those rows. See positive/pinch.md (4), (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

variable {V C n : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype n] [DecidableEq n] {K m r N : ℕ} {site : Fin K → V}

/-- The extra drift in a single slot while the slot has positive remaining life. -/
def maskOne (site : Fin K → V) (m : ℕ) (δ₁ : Fin K → V → ℝ) (j : Fin K) (x : V) :=
  if count site x (j.val+1) < m then δ₁ j x else 0

/-- The extra drift on a pair of slots while both still have positive remaining life. -/
def maskTwo (site : Fin K → V) (m : ℕ) (δ₂ : Fin K → V → V → ℝ)
    (j : Fin K) (x y : V) :=
  if count site x (j.val+1) < m ∧ count site y (j.val+1) < m then δ₂ j x y else 0

omit [Fintype V] in
theorem open_deadline {j : Fin K} {z : Fin r → Lift.Slot V K}
    (hj : j.val < Lift.deadline site m z) (a : Fin r) :
    count site (Lift.sites z a) (j.val+1) < m := by
  have hf : Lift.fraction site m z ≠ 0 := fun h => by simp [Lift.deadline,h] at hj
  rw [Lift.deadline,ite_eq_right hf] at hj
  have hd := (Lift.stop_open j z).mp hj a
  have ho : own site m (z a).1 (z a).2 ≠ 0 := by
    intro h
    exact hf (prod_eq_zero (mem_univ a) (by rw [h,Real.sqrt_zero]))
  have he : count site (z a).1 (z a).2 < m := by
    by_contra hn
    have h₁ : ¬ count site (z a).1 ((z a).2.val+1) < m :=
      fun h => hn ((count_mono _ (Nat.le_succ _)).trans_lt h)
    apply ho
    simp [own,life,hn,h₁]
  exact (count_mono _ hd).trans_lt he

omit [DecidableEq V] in
/-- In the endpoint estimate it suffices to have the perturbation identity on active fibers. -/
theorem answers_sub_live (step : V × Fin m ≃ Fin K) (start : V → Fin m → ℕ) (hs : Sweep step start)
    (hN : ∀ x u, (step (x,u)).val < start x u + N) {θ γ : Fin K → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hw : ∀ k, (θ k * γ k) ^ 2 ≤ l / m) (hθ : ∀ k, |θ k| ≤ 2) (τ : ℕ)
    (e : n → ℕ) (c : n → ℝ) (p : n → C) (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1)
    (R δ : Fin K → C → ℝ) (B : ℕ → Matrix V C ℝ)
    (hR : ∀ k : Fin K, ∀ a, k.val < e a → R k (p a) = γ k * B k.val (step.symm k).1 (p a) + δ k (p a))
    (F T : Fin m → Matrix V C ℝ) (hF : ∀ x u a, (step (x,u)).val < e a → (step (x,u)).val < τ →
      F u x (p a) = B (start x u) x (p a)) (I : C → Prop) :
    norm 2 (keep (fun _ a => I (p a)) (answers τ θ e c p R -
      phaseRows step (fun k => θ k * γ k) τ e c p T)) ≤
      √l * root (fun u => norm 2 (keep (fun _ y => I y) (F u - T u))) +
        (√(l / m * (N^2 * ∑ j ∈ range τ, ∑ x, ∑ y, (B (j+1) x y - B j x y)^2)) +
          2 * norm 2 (keep (fun k y => I y ∧ k.val < τ) (Matrix.of δ))) := by
  let R' := fun k : Fin K => fun y => γ k * B k.val (step.symm k).1 y + δ k y
  have he : answers τ θ e c p R = answers τ θ e c p R' := by
    ext k a
    by_cases hk : k.val < e a
    · simp [answers,R',hR k a hk]
    · simp [answers,hk]
  rw [he]
  exact answers_sub step start hs hN hl hw hθ τ e c p hc R' δ B (fun _ _ => rfl) F T hF I

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
