module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Sign

/-! Reducing words of null directions to signed planar words at the same positions,
first on the torus and then in the limiting state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset

variable {n : ℕ} {s D : Finset (Fin n)} {f : Fin n → Fin N → ℝ}

theorem sum_paying {α γ : Type} (u : Finset α) (t : Finset γ) (A B : α → ℝ) (C : γ → α → ℝ)
    (hB : ∀ a ∈ u, 0 ≤ B a) (hC : ∀ c a, 0 ≤ C c a)
    (hs : ∀ a ∈ u, ∃ c ∈ t, A a ≤ C c a) :
    (∑ a ∈ u, A a * B a) ≤ ∑ c ∈ t, ∑ a ∈ u, C c a * B a := by
  rw [sum_comm (s := t)]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨c, hc, h⟩ := hs a ha
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h.trans (single_le_sum (fun d _ => hC d a) hc)) (hB a ha)

theorem edges_le_planar (hij : i ≠ j) {r : Fin n → Fin n → ℝ}
    (hr : ∀ k l, 0 ≤ r k l ∧ r k l ≤ 2) (hs : CanSign r s D)
    (t : Finset (Fin n → Bool)) (ht : ∀ c, c ∈ t)
    (B : Equiv.Perm (Fin n ×ₗ Bool) → ℝ) (hB : ∀ σ ∈ matchings (seats s D), 0 ≤ B σ) :
    (∑ σ ∈ matchings (seats s D), edgeProd (fun p q => r (ofLex p).1 (ofLex q).1 / 2) σ * B σ) ≤
    ∑ c ∈ t, ∑ σ ∈ matchings (seats s D), edgeProd (fun p q =>
      skew i (direction j (c (ofLex p).1)) (direction j (c (ofLex q).1)) / 2) σ * B σ := by
  refine sum_paying _ _ _ _ _ hB ?_ ?_
  · intro c σ
    rw [edgeProd]
    exact prod_nonneg fun _ _ => div_nonneg
      (skew_bounds (direction_unit hij _).le (direction_unit hij _).le).1 zero_le_two
  · intro σ hσ
    obtain ⟨c, hc⟩ := hs σ hσ
    exact ⟨c, ht c, edgeProd_le_sign hij hr hσ hc⟩

theorem pack_le_planar {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {u v : E → I} {J : E → ℝ} (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {r : Fin n → Fin n → ℝ}
    (hr : ∀ k l, 0 ≤ r k l ∧ r k l ≤ 2) (hs : CanSign r s D) (x : Fin n → I) :
    pack u v hJ i j r x s D ≤ ∑ c : Fin n → Bool,
      pack u v hJ i j (fun k l => skew i (direction j (c k)) (direction j (c l))) x s D := by
  simp only [pack, wire]
  rw [← sum_div]
  refine div_le_div_of_nonneg_right (edges_le_planar hij hr hs univ mem_univ _ ?_) ENNReal.toReal_nonneg
  exact fun σ hσ => ((wick_bound (u := u) (v := v) hij hJ (fun p : Fin n ×ₗ Bool => x (ofLex p).1)
    (seats s D) (q := 1) (fun _ => one_pos) le_rfl).1 σ hσ).1

theorem word_le_planar (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 ≤ 1)
    (hs : CanSign (fun k l => skew i (f k) (f l)) s D) (R : ℕ) (hd : 0 ≤ double i j ν R)
    (x : Fin n → Site) :
    Circle.word i j ν R f x s D ≤ ∑ c : Fin n → Bool, Circle.word i j ν R (direction j ∘ c) x s D := by
  simp only [Circle.word]
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_of_tendsto_of_tendsto (tendsto_pack h hij f x s D)
    (tendsto_finsetSum univ fun c _ => tendsto_pack h hij (direction j ∘ c) x s D) ?_
  exact Eventually.of_forall fun k => pack_le_planar hij (strength h k)
    (fun a b => skew_bounds (hf a) (hf b)) hs _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
