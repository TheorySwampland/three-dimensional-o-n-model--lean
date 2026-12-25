module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Layer.Result

/-! Several layers together: the parts deleted in the layers are combined, and the overlaps
of the layers are added. See the example in non-gaussianity/positive/prune.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

theorem power_sum_le {B : ℕ} (z : Fin B → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    (∑ l, z l) ^ (2*r) ≤ (B:ℝ) ^ (2*r) * ∑ l, z l ^ (2*r) := by
  have h0 (l : Fin B) : 0 ≤ z l ^ (2*r) := (even_two_mul r).pow_nonneg _
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp [show r ≠ 0 by omega]
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image (univ : Finset (Fin B)) (fun l => |z l|)
    ⟨⟨0, hB⟩, mem_univ _⟩
  have h1 : |∑ l, z l| ≤ B * |z m| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l hl => hm l hl).trans ?_)
    simp
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 (2*r)
  rw [(even_two_mul r).pow_abs, mul_pow, (even_two_mul r).pow_abs] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun l _ => h0 l) (mem_univ m)) (by positivity))

/-- A sum over the coordinates by layers. -/
theorem sum_layer {I : Type} [Fintype I] {B : ℕ} (layer : I → Fin B) (f : I → ℝ) :
    ∑ i, f i = ∑ l, ∑ i : {i // layer i = l}, f i := by
  rw [← (Equiv.sigmaFiberEquiv layer).sum_comp, Fintype.sum_sigma]
  rfl

variable {V Ω I : Type} [MeasurableSpace Ω] {K b : ℕ} {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Record K}

omit [MeasurableSpace Ω] in
theorem prod_mem {B : ℕ} {e : Fin B → ℝ} (h : ∀ l, 0 ≤ e l ∧ e l ≤ 1) (s : Finset (Fin B)) :
    (0 ≤ ∏ l ∈ s, e l ∧ ∏ l ∈ s, e l ≤ 1) ∧ 1 - ∏ l ∈ s, e l ≤ ∑ l ∈ s, (1 - e l) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih
    obtain ⟨h4, h5⟩ := h a
    refine ⟨⟨mul_nonneg h4 h1, (mul_le_of_le_one_left h1 h5).trans h2⟩, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h2)]

/-- The overlaps of all layers together. -/
theorem union_overlap [Fintype I] (hq : Regular q μ) {B : ℕ} (layer : I → Fin B)
    {e : Fin B → Record K → Ω → ℝ} (te : ∀ l ξ, Tame (e l ξ)) (he : ∀ l ξ ω, 0 ≤ e l ξ ω ∧ e l ξ ω ≤ 1)
    {U : I → Ω → ℝ} (hU : ∀ i, Tame (U i)) (c : I → ℝ) {r : ℕ} (hr : 1 ≤ r) {G : ℝ}
    (hG : ∀ l, P.pair q μ b (fun ξ₁ ω₁ ξ₂ ω₂ => e l ξ₁ ω₁ * e l ξ₂ ω₂ *
      (∑ i : {i // layer i = l}, (U i ω₁ - c i) * (U i ω₂ - c i)) ^ (2*r)) ξ ≤ G) :
    P.pair q μ b (fun ξ₁ ω₁ ξ₂ ω₂ => (∏ l, e l ξ₁ ω₁) * (∏ l, e l ξ₂ ω₂) *
      (∑ i, (U i ω₁ - c i) * (U i ω₂ - c i)) ^ (2*r)) ξ ≤ (B:ℝ) ^ (2*r) * (B * G) := by
  have hX (i : I) (_ : Record K) := tame_sub_const (hU i) (c i)
  have tp (ξ : Record K) : Tame fun ω => ∏ l, e l ξ ω := tame_prod univ fun l _ => te l ξ
  let F (l : Fin B) (ξ₁ : Record K) (ω₁ : Ω) (ξ₂ : Record K) (ω₂ : Ω) : ℝ :=
    e l ξ₁ ω₁ * e l ξ₂ ω₂ * (∑ i : {i // layer i = l}, (U i ω₁ - c i) * (U i ω₂ - c i)) ^ (2*r)
  have hF (l : Fin B) (ξ₁ : Record K) (ω₁ : Ω) (ξ₂ : Record K) : Integrable (F l ξ₁ ω₁ ξ₂) μ :=
    (((tame_const _).mul (te l ξ₂)).mul (tame_pow (tame_sum univ fun (i : {i // layer i = l}) _ =>
      (tame_const (U i ω₁ - c i)).mul (hX i ξ₂)) (2*r))).integrable
  have hF' (l : Fin B) (ξ₁ : Record K) : Integrable (fun ω₁ => P.cond q μ b (F l ξ₁ ω₁) ξ) μ :=
    (tame_cond_pow (I := {i // layer i = l}) (P := P) (l := b) (ξ := ξ) (μ := μ) hq (2*r) (te l)
      (te l) (fun i => hX i) (fun i => hX i) ξ₁).integrable
  have h1 : P.pair q μ b (fun ξ₁ ω₁ ξ₂ ω₂ => (∏ l, e l ξ₁ ω₁) * (∏ l, e l ξ₂ ω₂) *
      (∑ i, (U i ω₁ - c i) * (U i ω₂ - c i)) ^ (2*r)) ξ ≤
        P.cond q μ b (fun ξ₁ ω₁ => (B:ℝ) ^ (2*r) * ∑ l, P.cond q μ b (F l ξ₁ ω₁) ξ) ξ := by
    refine P.cond_mono hq (fun ξ₁ => (tame_cond_pow (P := P) (l := b) (ξ := ξ) (μ := μ) hq (2*r) tp
      tp hX hX ξ₁).integrable) (fun ξ₁ => (integrable_finsetSum _ fun l _ => hF' l ξ₁).const_mul _)
      fun ξ₁ ω₁ => ?_
    rw [← P.cond_sum hq _ fun l _ ξ₂ => hF l ξ₁ ω₁ ξ₂, ← P.cond_smul]
    refine P.cond_mono hq (fun ξ₂ => (((tame_const _).mul (tp ξ₂)).mul (tame_pow (tame_sum univ
      fun i _ => (tame_const (U i ω₁ - c i)).mul (hX i ξ₂)) (2*r))).integrable)
      (fun ξ₂ => (integrable_finsetSum _ fun l _ => hF l ξ₁ ω₁ ξ₂).const_mul _) fun ξ₂ ω₂ => ?_
    have m1 := prod_mem (fun l => he l ξ₁ ω₁) univ
    have m2 := prod_mem (fun l => he l ξ₂ ω₂) univ
    have h2 := power_sum_le (fun l => ∑ i : {i // layer i = l}, (U i ω₁ - c i) * (U i ω₂ - c i)) hr
    rw [← sum_layer layer fun i => (U i ω₁ - c i) * (U i ω₂ - c i)] at h2
    refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg m1.1.1 m2.1.1)).trans ?_
    rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (by positivity)
    have h3 (ξ : Record K) (ω : Ω) : ∏ l, e l ξ ω ≤ e l ξ ω := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ l)]
      exact mul_le_of_le_one_right (he l ξ ω).1 (prod_mem (fun l => he l ξ ω) _).1.2
    exact mul_le_mul_of_nonneg_right (mul_le_mul (h3 ξ₁ ω₁) (h3 ξ₂ ω₂) m2.1.1 (he l ξ₁ ω₁).1)
      ((even_two_mul r).pow_nonneg _)
  refine h1.trans ?_
  rw [P.cond_smul, P.cond_sum hq _ fun l _ ξ₁ => hF' l ξ₁]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun l _ => hG l).trans ?_) (by positivity)
  simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
