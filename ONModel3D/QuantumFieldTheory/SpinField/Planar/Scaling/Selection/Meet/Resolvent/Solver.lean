module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Formal

/-! One source solver for all interior rows of the nonlinear
comparison. The prescribed central coordinate is exact after every
positive-degree truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent

open Green Real Filter Finset

open Asymptotics

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : H →L[ℝ] X} {l : Filter ι} {a : ι → ℝ} {n : ι → ℕ}
    {U V : ι → ℤ → H →L[ℝ] G} {W : ι → X × Sequence G →L[ℝ] Sequence H}

/-- The center and source injections of the same real solution. -/
def pin (W : ι → X × Sequence G →L[ℝ] Sequence H) (s : ι) :=
  (W s).comp (ContinuousLinearMap.inl ℝ X (Sequence G))

def force (W : ι → X × Sequence G →L[ℝ] Sequence H) (s : ι) :=
  (W s).comp (ContinuousLinearMap.inr ℝ X (Sequence G))

def lift (W : ι → X × Sequence G →L[ℝ] Sequence H) :=
  observe (pin W) (fun _ => FormalMultilinearSeries.id ℝ X 0)

def read (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] (i : ι → ℤ)
    (s : ι) : Sequence G →L[ℝ] G := BoundedContinuousFunction.evalCLM ℝ (i s)

theorem Uniform.inject {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (h : Uniform l a P n U V W) (J : Z →L[ℝ] X × Sequence G) :
    Slow l a (fun s => (W s).comp J) := by
  intro ε he
  exact (IsBigO.of_norm_le (fun s => (W s).opNorm_comp_le J)).trans
    (((h.1 ε he).norm_left.const_mul_left ‖J‖).congr_left fun _ => mul_comm _ _)

theorem Uniform.solver (h : Uniform l a P n U V W) (ha : PositiveScale l a)
    {i : ι → ℤ} (hi : ∀ᶠ s in l, (i s).natAbs ≤ n s) (m : ℕ) :
    Solver l a m (lift W) (force W)
      (fun s => observation (U s) (V s) (i s)) (read G i) := by
  refine ⟨?_,?_,h.inject (ContinuousLinearMap.inr ℝ X (Sequence G)),?_,?_,?_⟩
  · intro s
    apply ContinuousMultilinearMap.ext
    intro x
    rw [lift,observe,ContinuousLinearMap.compFormalMultilinearSeries_apply',
      FormalMultilinearSeries.id_apply_zero,map_zero]
    rfl
  · have hc : Controlled l a (fun _ => FormalMultilinearSeries.id ℝ X 0) :=
      fun _ => slow_of_bound ha (isBigO_const_one _ _ _)
    exact hc.observe (h.inject (ContinuousLinearMap.inl ℝ X (Sequence G)))
  · apply slow_of_bound ha
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards with s
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact f.norm_coe_le_norm (i s)
  · intro j _
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [h.2,hi] with s hs hu
    have he : observe (fun t => observation (U t) (V t) (i t)) (lift W) s j = 0 := by
      ext x
      let z := FormalMultilinearSeries.id ℝ X 0 j x
      exact (hs (z,0)).2 (i s) hu
    rw [he,norm_zero]
    exact (rate_pos _ _ _).le
  · apply IsBigO.of_norm_eventuallyLE
    filter_upwards [h.2,hi] with s hs hu
    have he : read G i s = (observation (U s) (V s) (i s)).comp (force W s) := by
      apply ContinuousLinearMap.ext
      intro f
      exact ((hs (0,f)).2 (i s) hu).symm
    rw [he,sub_self,norm_zero]
    exact (rate_pos _ _ _).le

variable {q : ι → FormalMultilinearSeries ℝ (Sequence H) (Sequence G)}

/-- One formal trajectory for every test position and final degree. -/
def expansion (W : ι → X × Sequence G →L[ℝ] Sequence H)
    (q : ι → FormalMultilinearSeries ℝ (Sequence H) (Sequence G)) :=
  solution (lift W) q (force W)

theorem Uniform.controlled (h : Uniform l a P n U V W) (ha : PositiveScale l a)
    (hq : Controlled l a q) : Controlled l a (expansion W q) := by
  have hs := h.solver ha (i := fun _ => 0) (Eventually.of_forall (fun _ => by simp)) 0
  exact Green.controlled ha hs.lift hq hs.inverse

theorem Uniform.center (h : Uniform l a P n U V W) (h₁ : ∀ s, q s 1 = 0)
    (y : ι → X) {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ s in l, P (jet (expansion W q) m y s 0) = y s := by
  filter_upwards [h.2] with s hs
  have hc (j : ℕ) : P (term (expansion W q) j y s 0) =
      FormalMultilinearSeries.id ℝ X 0 j (fun _ => y s) := by
    let b := FormalMultilinearSeries.id ℝ X 0 j (fun _ => y s)
    let g := (q s).comp (expansion W q s) j (fun _ => y s)
    rw [term,expansion,solution,solve_eq (h₁ s)]
    change P (W s (b,0) 0 + W s (0,g) 0) = b
    rw [map_add,(hs (b,0)).1,(hs (0,g)).1,add_zero]
  rw [jet_eq_sum]
  change P (BoundedContinuousFunction.evalCLM ℝ 0
    (∑ j ∈ range (m+1), term (expansion W q) j y s)) = _
  rw [map_sum,map_sum]
  simp only [BoundedContinuousFunction.evalCLM_apply,hc]
  rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega)) ?_,
    FormalMultilinearSeries.id_apply_one]
  intro j _ hj
  by_cases h₀ : j = 0
  · subst j; exact FormalMultilinearSeries.id_apply_zero _ _ _ _
  rw [FormalMultilinearSeries.id_apply_of_one_lt _ _ _ (show 1 < j by omega)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent
