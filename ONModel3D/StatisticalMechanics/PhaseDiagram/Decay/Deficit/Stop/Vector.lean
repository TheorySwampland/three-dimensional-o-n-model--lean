module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Change
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Noise

/-! One column of tables, frozen at the endpoints, as a vector valued martingale with drift,
positive/single.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open Finset MeasureTheory

variable {V Ω : Type} [MeasurableSpace Ω] {K : ℕ} {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- The sum of a centered noise over the later reports is zero. -/
theorem sum_block_noise (hq : Regular q μ) {ε : ℕ → Record K → ℝ} (hε : Row.Noise (P.tree hq) K ε)
    (i : Fin K) (ξ : Record K) : ∑ ξ' ∈ block i.val ξ, (P.tree hq).weight ξ' * ε i.val ξ' = 0 := by
  classical
  have h₁ := hε.center i.val i.isLt (fun ξ' => if ξ' ∈ block i.val ξ then 1 else 0) fun ξ₁ ξ₂ h => by
    have h₂ : ξ₁ ∈ block i.val ξ ↔ ξ₂ ∈ block i.val ξ := by
      rw [mem_block,mem_block]
      exact ⟨fun h₃ => h₃.trans h,fun h₃ => h₃.trans h.symm⟩
    simp only [h₂]
  rw [Schatten.Tree.mean] at h₁
  refine Eq.trans ?_ h₁
  rw [← sum_filter_add_sum_filter_not univ (fun ξ' => ξ' ∈ block i.val ξ)]
  rw [sum_eq_zero (s := univ.filter fun ξ' => ξ' ∉ block i.val ξ),add_zero]
  · refine sum_congr (by ext ξ'; simp) fun ξ' hξ' => ?_
    rw [ite_eq_left (mem_filter.mp hξ').2,one_mul]
  · intro ξ' hξ'
    rw [ite_eq_right (mem_filter.mp hξ').2,zero_mul,mul_zero]

variable {n X : Type} [Fintype n] (e : n → ℕ) (c : n → ℝ) (p : n → X)

/-- A column at a time, frozen at the endpoints. -/
def vector (b : ℕ → Record K → X → ℝ) (k : ℕ) (ξ : Record K) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 fun a => c a * b (min k (e a)) ξ (p a)

/-- A change of the column at a step, for the rows which are alive after the step. -/
def shift (h : Fin K → Record K → X → ℝ) (i : Fin K) (ξ : Record K) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 fun a => if i.val < e a then c a * h i ξ (p a) else 0

theorem norm_shift (h : Fin K → Record K → X → ℝ) (i : Fin K) (ξ : Record K) :
    ‖shift e c p h i ξ‖ ^ 2 = ∑ a, if i.val < e a then (c a * h i ξ (p a)) ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun a _ => ?_
  simp only [shift]
  split_ifs
  · rw [Real.norm_eq_abs,sq_abs]
  · simp

omit [Fintype n] in
theorem vector_eq {b : ℕ → Record K → X → ℝ} {h f : Fin K → Record K → X → ℝ}
    (hs : ∀ (i : Fin K) ξ x, b (i.val+1) ξ x - b i.val ξ x = h i ξ x + f i ξ x) (ξ : Record K) {k : ℕ}
    (hk : k ≤ K) : vector e c p b k ξ = vector e c p b 0 ξ + (partialSum (shift e c p h) k ξ +
      partialSum (shift e c p f) k ξ) := by
  induction k with
  | zero => rw [partialSum_zero,partialSum_zero,add_zero,add_zero]
  | succ k ih =>
    have hk' : k < K := hk
    have h₁ : vector e c p b (k+1) ξ = vector e c p b k ξ +
        (shift e c p h ⟨k,hk'⟩ ξ + shift e c p f ⟨k,hk'⟩ ξ) := by
      ext a
      simp only [vector,shift,WithLp.ofLp_add,Pi.add_apply]
      by_cases h₂ : k < e a
      · rw [ite_eq_left h₂,ite_eq_left h₂,min_eq_left (by omega : k+1 ≤ e a),min_eq_left h₂.le]
        have h₃ := hs ⟨k,hk'⟩ ξ (p a)
        simp only at h₃
        linear_combination c a * h₃
      · rw [ite_eq_right h₂,ite_eq_right h₂,min_eq_right (by omega : e a ≤ k+1),
          min_eq_right (by omega : e a ≤ k)]
        ring
    rw [h₁,ih hk'.le,partialSum_step _ hk',partialSum_step _ hk']
    abel

/-- The noise of a column is a martingale difference. -/
theorem shift_difference (hq : Regular q μ) {ε : ℕ → Record K → ℝ} (hε : Row.Noise (P.tree hq) K ε)
    {h : Fin K → Record K → X → ℝ} (hh : ∀ i : Fin K, Known i.val (h i)) :
    Difference (P.tree hq).weight (shift e c p fun i ξ x => ε i.val ξ * h i ξ x) := by
  refine ⟨fun i ξ ξ' hs => ?_,fun i ξ => ?_⟩
  · have h₁ : ε i.val ξ = ε i.val ξ' := hε.known i.val i.isLt ξ ξ' hs
    have h₂ := hh i ξ ξ' (hs.mono (Nat.le_succ _))
    simp only [shift,h₁,h₂]
  · ext a
    simp only [shift,WithLp.ofLp_sum,WithLp.ofLp_smul,Finset.sum_apply,Pi.smul_apply,
      WithLp.ofLp_zero,Pi.zero_apply,smul_eq_mul]
    by_cases h₁ : i.val < e a
    · simp only [h₁,ite_true]
      have h₂ := sum_block_noise hq hε i ξ
      have h₃ : ∑ ξ' ∈ block i.val ξ, (P.tree hq).weight ξ' * (c a * (ε i.val ξ' * h i ξ' (p a))) =
          c a * h i ξ (p a) * ∑ ξ' ∈ block i.val ξ, (P.tree hq).weight ξ' * ε i.val ξ' := by
        rw [mul_sum]
        refine sum_congr rfl fun ξ' hξ' => ?_
        rw [← hh i ξ ξ' (mem_block.mp hξ')]
        ring
      rw [h₃,h₂,mul_zero]
    · simp [h₁]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
