module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.ErgodicLine
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.PercolationLaw

/-! Finite edge insertion, scalar-phase/README.md §4.1 (12).
On each observed edge a target digit two has at most two preimages.
Their masses are related by the exact zero-to-two factor. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open MeasureTheory
open scoped ENNReal

def insertLine (F : Finset LatticeBond) (ω : Line) : Line :=
  fun e => if e ∈ F ∧ ω e = 0 then 2 else ω e

theorem measurable_insertLine (F : Finset LatticeBond) : Measurable (insertLine F) := by
  refine Measurable.of_eval fun e => ?_
  exact (measurable_of_countable (fun a : Digit => if e ∈ F ∧ a = 0 then 2 else a)).comp
    (measurable_pi_apply e)

theorem insertLine_insert (F : Finset LatticeBond) (e : LatticeBond) :
    insertLine (insert e F) = insertLine {e} ∘ insertLine F := by
  funext ω i
  by_cases hi : i = e <;> by_cases hF : i ∈ F <;> by_cases hz : ω i = 0 <;>
    simp only [Function.comp_apply,insertLine,Finset.mem_insert,Finset.mem_singleton,
      hi,hF,hz] <;> simp_all

theorem table_zero_two (β : ℝ) (S : Finset LatticeBond) (a : ↥S → Digit)
    (i : ↥S) (hi : a i = 2) (σ : Spins) :
    table β S a σ = (Real.cosh β - 1) * table β S (Function.update a i 0) σ := by
  rw [table_apply,table_apply,
    ← Finset.mul_prod_erase Finset.univ (fun j : ↥S => factor β j.val (a j) σ)
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ
      (fun j : ↥S => factor β j.val (Function.update a i 0 j) σ) (Finset.mem_univ i),
    hi,Function.update_self,factor_insert,mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => ?_))
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem insert_preimage (e : LatticeBond) (S : Finset LatticeBond) (a : ↥S → Digit) :
    (insertLine {e} ⁻¹' cylinder S a ⊆ cylinder S a) ∨
      ∃ i : ↥S, a i = 2 ∧ insertLine {e} ⁻¹' cylinder S a ⊆
        cylinder S a ∪ cylinder S (Function.update a i 0) := by
  by_cases hs : ∃ i : ↥S, i.val = e ∧ a i = 2
  · obtain ⟨i,rfl,hi⟩ := hs
    refine Or.inr ⟨i,hi,?_⟩
    intro ω hω
    change ∀ j : ↥S, insertLine {i.val} ω j.val = a j at hω
    by_cases hz : ω i.val = 0
    · refine Or.inr fun j => ?_
      by_cases hj : j = i
      · subst j
        rw [Function.update_self,hz]
      · have he : j.val ≠ i.val := fun he => hj (Subtype.ext he)
        simpa only [Function.update_of_ne hj,insertLine,Finset.mem_singleton,he,
          false_and,ite_false] using hω j
    · refine Or.inl fun j => ?_
      by_cases he : j.val = i.val
      · simpa [insertLine,he,hz] using hω j
      · simpa [insertLine,he] using hω j
  · refine Or.inl fun ω hω j => ?_
    have hj : insertLine {e} ω j.val = a j := hω j
    unfold insertLine at hj
    split at hj
    · rename_i he
      exact (hs ⟨j,Finset.mem_singleton.mp he.1,hj.symm⟩).elim
    · exact hj

variable {μ : Measure Line} [IsProbabilityMeasure μ] {β : ℝ}

private theorem insert_single_le (b : Colour) (hb : 0 < β)
    (h : ∀ (S : Finset LatticeBond) (a : ↥S → Digit),
      μ.real (cylinder S a) = readings (state b β) (table β S a)) (e : LatticeBond) :
    μ.map (insertLine {e}) ≤ ENNReal.ofReal (1 + (Real.cosh β - 1)⁻¹) • μ := by
  have hp : 0 < Real.cosh β - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hb.ne')
  have hf := μ.smul_finite (c := ENNReal.ofReal (1 + (Real.cosh β - 1)⁻¹)) ENNReal.ofReal_ne_top
  refine line_measure_le_real fun S a => ?_
  rw [map_measureReal_apply (measurable_insertLine _) (measurableSet_cylinder _ _),
    measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by positivity),add_mul,one_mul]
  rcases insert_preimage e S a with hs | ⟨i,hi,hs⟩
  · exact (measureReal_mono hs).trans (le_add_of_nonneg_right
      (mul_nonneg (inv_nonneg.mpr hp.le) measureReal_nonneg))
  · refine ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans_eq ?_
    have hr : μ.real (cylinder S a) =
        (Real.cosh β - 1) * μ.real (cylinder S (Function.update a i 0)) := by
      rw [h,h,readings,readings,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (table_zero_two β S a i hi))
    rw [hr, inv_mul_cancel_left₀ hp.ne']

theorem insertLine_le (b : Colour) (hb : 0 < β)
    (h : ∀ (S : Finset LatticeBond) (a : ↥S → Digit),
      μ.real (cylinder S a) = readings (state b β) (table β S a)) (F : Finset LatticeBond) :
    μ.map (insertLine F) ≤ ENNReal.ofReal (1 + (Real.cosh β - 1)⁻¹) ^ F.card • μ := by
  induction F using Finset.induction_on with
  | empty =>
    have he : insertLine ∅ = id := by funext ω i; simp [insertLine]
    simp [he]
  | insert e F he ih =>
    rw [insertLine_insert,← Measure.map_map (measurable_insertLine _) (measurable_insertLine _),
      Finset.card_insert_of_notMem he,pow_succ,mul_smul]
    refine (Measure.map_mono ih (measurable_insertLine _)).trans ?_
    rw [Measure.map_smul _ (measurable_insertLine _).aemeasurable]
    refine Measure.le_iff'.mpr fun A => ?_
    rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_right (Measure.le_iff'.mp (insert_single_le b hb h e) A) _

theorem insertLine_ac (b : Colour) (hb : 0 < β)
    (h : ∀ (S : Finset LatticeBond) (a : ↥S → Digit),
      μ.real (cylinder S a) = readings (state b β) (table β S a)) (F : Finset LatticeBond) :
    μ.map (insertLine F) ≪ μ :=
  Measure.absolutelyContinuous_of_le_smul (insertLine_le b hb h F)

theorem open_box (b : Colour) (hb : 0 < β)
    (h : ∀ (S : Finset LatticeBond) (a : ↥S → Digit),
      μ.real (cylinder S a) = readings (state b β) (table β S a))
    (ν : Measure Line) [IsProbabilityMeasure ν] (r : ℕ) :
    ∃ T : Net → Net, (∀ ω, support (T ω) = support ω ∪ ↑(core r)) ∧
      Measurable T ∧ (μ.prod ν).map T ≪ μ.prod ν := by
  refine ⟨Prod.map (insertLine (core r)) id, ?_, (measurable_insertLine _).prodMap measurable_id, ?_⟩
  · intro ω
    ext e
    by_cases he : e ∈ core r <;> by_cases hz : ω.1 e = 0 <;> simp [support,insertLine,he,hz]
  · rw [← Measure.map_prod_map μ ν (measurable_insertLine _) measurable_id,Measure.map_id]
    exact (insertLine_ac b hb h _).prod .rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
