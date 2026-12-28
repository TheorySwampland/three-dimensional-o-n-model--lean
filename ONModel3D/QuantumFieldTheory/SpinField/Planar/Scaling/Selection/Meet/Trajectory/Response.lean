module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Row
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One center-preserving power-series response on the long
window with an arbitrarily small exponential growth rate for
every prescribed degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory

open Asymptotics Green Resolvent Real Filter Finset
open scoped Topology

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : H →L[ℝ] X} {ρ : ℝ} {l : Filter ι} {n : ι → ℕ}
    {U V : ι → ℤ → H →L[ℝ] G} {W : ι → X × Sequence G →L[ℝ] Sequence H}

/-- Apply the same weighted inverse to a multilinear source,
including a possible central input. -/
theorem Solution.apply {k : ℕ}
    (h : Solution l P n U V W ρ)
    {p : ι → FormalMultilinearSeries ℝ X (Sequence G)}
    (hp : Mild l (fun s i => layer (p s) i k))
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) X)
    {w : ι → FormalMultilinearSeries ℝ X (Sequence H)}
    (hw : ∀ s v, w s k v = W s (b v, p s k v)) :
    Mild l (fun s i => layer (w s) i k) := by
  intro ε he
  let γ := min ε (ρ/2)
  have hγ : 0 < γ := lt_min he (half_pos h.positive)
  have hr : γ < ρ := (min_le_right _ _).trans_lt (half_lt_self h.positive)
  obtain ⟨A,hA,h₁⟩ := h.estimate _ hγ hr
  obtain ⟨B,hB,h₂⟩ := hp _ hγ
  refine ⟨A*(‖b‖+B),by positivity,?_⟩
  filter_upwards [h₁,h₂] with s hs ht
  intro i
  have hwgt : discount γ i ≤ discount ε i := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hwgt (by positivity : 0 ≤ A*(‖b‖+B)))
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (by positivity) (discount_pos _ _).le)
  intro v
  let D := ∏ j, ‖v j‖
  have hd : 0 ≤ D := prod_nonneg fun _ _ => norm_nonneg _
  have hc : ‖b v‖ ≤ (‖b‖+B)*D :=
    (b.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hd)
  have hf (j : ℤ) (_ : j.natAbs ≤ n s) :
      ‖p s k v j‖ ≤ (‖b‖+B)*D*discount γ j := by
    refine ((layer (p s) j k).le_opNorm v).trans ?_
    refine (mul_le_mul_of_nonneg_right (ht j) hd).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (norm_nonneg _)) hd) (discount_pos _ _).le
  rw [layer_apply,hw]
  refine (hs (b v,p s k v) ((‖b‖+B)*D) (by positivity) hc hf i).trans_eq ?_
  change A*((‖b‖+B)*D)*discount γ i = A*(‖b‖+B)*discount γ i*D
  ring

variable {q : ι → ℤ → FormalMultilinearSeries ℝ (H × H) G}

/-- The actual expansion for two-layer nonlinear updates. -/
def response (W : ι → X × Sequence G →L[ℝ] Sequence H)
    (n : ι → ℕ) (q : ι → ℤ → FormalMultilinearSeries ℝ (H × H) G) :=
  expansion W (fun s => rows (n s) (q s))

theorem response_eq (h₁ : ∀ s i, q s i 1 = 0)
    (W : ι → X × Sequence G →L[ℝ] Sequence H) (n : ι → ℕ) (s : ι) (k : ℕ)
    (v : Fin k → X) :
    response W n q s k v = W s (FormalMultilinearSeries.id ℝ X 0 k v,
      (rows (n s) (q s)).comp (response W n q s) k v) := by
  let b := FormalMultilinearSeries.id ℝ X 0 k v
  let g := (rows (n s) (q s)).comp (response W n q s) k v
  rw [response,expansion,solution,solve_eq (rows_zero (h₁ s) _)]
  change W s (b,0) + W s (0,g) = W s (b,g)
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]

theorem response_zero (h₀ : ∀ s i, q s i 0 = 0)
    (W : ι → X × Sequence G →L[ℝ] Sequence H) (n : ι → ℕ) (s : ι) :
    response W n q s 0 = 0 := by
  apply Green.centered (rows_zero (h₀ s) (n s))
  apply ContinuousMultilinearMap.ext
  intro v
  rw [Resolvent.lift,observe,ContinuousLinearMap.compFormalMultilinearSeries_apply',
    FormalMultilinearSeries.id_apply_zero,map_zero]
  rfl

theorem Solution.growth (h : Solution l P n U V W ρ) (hq : Growth l q)
    (h₁ : ∀ s i, q s i 1 = 0) :
    Growth l (fun s => layer (response W n q s)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let p := response W n q
    let t (s : ι) : FormalMultilinearSeries ℝ X (Sequence H) :=
      fun j => if j < k then p s j else 0
    have ht : Growth l (fun s => layer (t s)) := by
      intro j
      by_cases hj : j < k
      · have he (s : ι) (i : ℤ) : layer (t s) i j = layer (p s) i j := by
          ext x; rw [layer_apply,show t s j = p s j from ite_eq_left hj,layer_apply]
        simp only [he]
        exact ih j hj
      have hz (s : ι) (i : ℤ) : layer (t s) i j = 0 := by
        ext x; rw [layer_apply,show t s j = 0 from ite_eq_right hj]; rfl
      simp only [hz]
      exact Mild.const l _
    refine h.apply (w := response W n q) (ht.source hq n k) (FormalMultilinearSeries.id ℝ X 0 k) ?_
    intro s v
    have he : (rows (n s) (q s)).comp (p s) k = (rows (n s) (q s)).comp (t s) k := by
      exact Green.triangular (rows_zero (h₁ s) _) fun _ hj => (ite_eq_left hj).symm
    exact (response_eq h₁ W n s k v).trans (by rw [← he])

theorem Solution.center (h : Solution l P n U V W ρ) (h₁ : ∀ s i, q s i 1 = 0)
    (y : ι → X) {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ s in l, P (jet (response W n q) m y s 0) = y s := by
  filter_upwards [h.solves] with s hs
  have hc (j : ℕ) : P (term (response W n q) j y s 0) =
      FormalMultilinearSeries.id ℝ X 0 j (fun _ => y s) := by
    rw [term,response_eq h₁]
    exact (hs _).1
  rw [jet_eq_sum]
  change P (BoundedContinuousFunction.evalCLM ℝ 0
    (∑ j ∈ range (m+1), term (response W n q) j y s)) = _
  rw [map_sum,map_sum]
  simp only [BoundedContinuousFunction.evalCLM_apply,hc]
  rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega)) ?_,
    FormalMultilinearSeries.id_apply_one]
  intro j _ hj
  by_cases h₀ : j = 0
  · subst j; exact FormalMultilinearSeries.id_apply_zero _ _ _ _
  rw [FormalMultilinearSeries.id_apply_of_one_lt _ _ _ (show 1 < j by omega)]
  rfl

theorem Solution.step (h : Solution l P n U V W ρ) (h₁ : ∀ s i, q s i 1 = 0) :
    ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ n s → ∀ (k : ℕ) (v : Fin k → X),
      observation (U s) (V s) i (response W n q s k v) =
        (q s i).comp (adjacent (response W n q s) i) k v := by
  filter_upwards [h.solves] with s hs
  intro i hi k v
  conv_lhs => rw [response_eq h₁]
  rw [(hs _).2 i hi]
  change layer ((rows (n s) (q s)).comp (response W n q s)) i k v = _
  rw [rows_comp, ite_eq_left hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory
