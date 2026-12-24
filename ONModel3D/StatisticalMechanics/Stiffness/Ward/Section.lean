module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Slice

/-! The normal average of a symbol with at most Newton growth is continuous
at every nonzero tangential momentum inside the zone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open Filter MeasureTheory
open scoped Topology

theorem momentumSq_cons (t : ℝ) (p : Fin 2 → ℝ) :
    momentumSq (Fin.cons t p) = t ^ 2 + ∑ i, p i ^ 2 := by
  simp [momentumSq,Fin.sum_univ_succ]

theorem mem_interior_cons {d : ℕ} {t : ℝ} {p : Fin d → ℝ} :
    (Fin.cons t p : Fin (d+1) → ℝ) ∈ interior (cube (d+1)) ↔
      t ∈ Set.Ioo (-Real.pi) Real.pi ∧ p ∈ interior (cube d) := by
  simp only [interior_cube,Set.mem_pi,Set.mem_univ,forall_true_left,Fin.forall_fin_succ,
    Fin.cons_zero,Fin.cons_succ]

theorem continuous_cons {d : ℕ} (p : Fin d → ℝ) :
    Continuous fun t : ℝ => (Fin.cons t p : Fin (d+1) → ℝ) :=
  continuous_pi fun i => Fin.cases continuous_id (fun _ => continuous_const) i

theorem continuous_cons_right {d : ℕ} (t : ℝ) :
    Continuous fun p : Fin d → ℝ => (Fin.cons t p : Fin (d+1) → ℝ) :=
  continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i

theorem cons_ne_zero {d : ℕ} (t : ℝ) {p : Fin d → ℝ} (hp : p ≠ 0) :
    (Fin.cons t p : Fin (d+1) → ℝ) ≠ 0 := fun h => hp (funext fun i => congrFun h i.succ)

/-- The section over a nonzero tangential momentum is measurable. -/
theorem measurable_section {F : Momentum → ℂ} (hF : ContinuousOn F (interior zone \ {0}))
    {p : Fin 2 → ℝ} (hp : p ∈ interior (cube 2)) (h0 : p ≠ 0) :
    AEStronglyMeasurable (fun t : ℝ => F (Fin.cons t p))
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
  (hF.comp (continuous_cons p).continuousOn fun _ ht =>
    ⟨mem_interior_cons.mpr ⟨ht,hp⟩,cons_ne_zero _ h0⟩).aestronglyMeasurable measurableSet_Ioo

theorem continuousAt_section {F : Momentum → ℂ} (hF : ContinuousOn F (interior zone \ {0}))
    {C : ℝ} (hC : ∀ k ∈ zone, k ≠ 0 → momentumSq k * ‖F k‖ ≤ C)
    {p : Fin 2 → ℝ} (hp : p ∈ interior (cube 2)) (h0 : p ≠ 0) :
    ContinuousAt (fun p : Fin 2 → ℝ =>
      ∫ t in Set.Icc (-Real.pi) Real.pi, F (Fin.cons t p)) p := by
  simp only [integral_Icc_eq_integral_Ioo]
  let q (p : Fin 2 → ℝ) := ∑ i, p i ^ 2
  have hq : Continuous q := by
    unfold q
    fun_prop
  have hqp : 0 < q p := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h0
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,
      lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hi).symm⟩
  have hn : ∀ᶠ l in 𝓝 p, l ∈ interior (cube 2) ∧ l ≠ 0 ∧ q p / 2 < q l := by
    filter_upwards [isOpen_interior.mem_nhds hp,isOpen_ne.mem_nhds h0,
      hq.continuousAt.eventually (lt_mem_nhds (half_lt_self hqp))] with l h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  refine continuousAt_of_dominated (bound := fun _ => 2 * C / q p) ?_ ?_ ?_ ?_
  · filter_upwards [hn] with l hl
    exact measurable_section hF hl.1 hl.2.1
  · filter_upwards [hn] with l hl
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht => ?_)
    have hb := hC _ (interior_subset (mem_interior_cons.mpr ⟨ht,hl.1⟩)) (cons_ne_zero t hl.2.1)
    rw [momentumSq_cons] at hb
    rw [le_div_iff₀ hqp]
    have hm : q p / 2 * ‖F (Fin.cons t l)‖ ≤ (t ^ 2 + q l) * ‖F (Fin.cons t l)‖ :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg t,hl.2.2]) (norm_nonneg _)
    linarith only [hm,hb]
  · exact integrable_const _
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht => ?_)
    exact (hF.continuousAt ((isOpen_interior.sdiff isClosed_singleton).mem_nhds
      ⟨mem_interior_cons.mpr ⟨ht,hp⟩,cons_ne_zero t h0⟩)).comp
        (f := fun p : Fin 2 → ℝ => (Fin.cons t p : Momentum)) (continuous_cons_right t).continuousAt

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
