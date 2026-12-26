module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Same

/-! A uniform tilt changes by at most an exponential in the number of affected words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

theorem same_route (G : Graph N V E) (s : ℝ) {e : E} {x y : Snapshot N V E}
    (h : Outside.Same e x y) (l : List (Link E × Bool))
    (hl : ∀ a ∈ l, a.1.2.1.1 ≠ e) :
    route (graph G) l (View.phase G s x) = route (graph G) l (View.phase G s y) := by
  induction l with
  | nil =>
    rw [route_nil]
    rfl
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    have h₁ := same_graph G s h a (hl _ List.mem_cons_self)
    have h₂ := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
    rw [route_cons, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.mul_apply, h₂]
    cases b
    · exact congrArg (· * _) (congrArg Inv.inv h₁)
    · exact congrArg (· * _) h₁

theorem Lift.same (h : Lift G X Y i k q m) (s : ℝ)
    {e : E} {x y : Snapshot N V E} (hx : Outside.Same e x y) (he : e ∉ Y) :
    observe G s q x = observe G s q y := by
  obtain ⟨l, _, ha, ht⟩ := h.path
  have hl (a) (hh : a ∈ l) : a.1.2.1.1 ≠ e :=
    fun eq => he (eq ▸ (ha a hh).1)
  have h₁ := same_anchor G s hx i k
  rw [← ht, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.mul_apply,
    same_route G s hx l hl] at h₁
  exact congrArg XY.re (mul_right_cancel h₁)

variable [Fintype J] [DecidableEq V] [DecidableEq E]

theorem Patch.oscillation (P : Patch G ξ k m) (s : ℝ)
    {e : E} {x y : Snapshot N V E} (h : Outside.Same e x y) :
    (∑ j, observe G s (ξ j) x) - (∑ j, observe G s (ξ j) y) ≤ 2 * (m : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  have hj (j : J) : observe G s (ξ j) x - observe G s (ξ j) y ≤
      if e ∈ P.edges j then (2 : ℝ) else 0 := by
    split
    next =>
      linarith only [(abs_le.mp (observe_le G s (ξ j) x)).2,
        (abs_le.mp (observe_le G s (ξ j) y)).1]
    next he => rw [(P.lift j).same s h he, sub_self]
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (P.touch_card e)) zero_le_two

theorem Patch.stable (P : Patch G ξ k m) (s : ℝ) (Y : Finset E) {v : ℝ}
    (hv : 0 ≤ v) (hv₁ : v ≤ 1) :
    Outside.Stable Y (Real.exp (2 * m)) (tilt G s ξ (fun _ => v)) := by
  intro e _ x y h
  rw [tilt_uniform, tilt_uniform, ← Real.exp_add, Real.exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_left (P.oscillation s h) hv
  linarith only [h₁, mul_le_mul_of_nonneg_right hv₁ (Nat.cast_nonneg (α := ℝ) m)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
