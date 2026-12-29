module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Transfer
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! # Reading a finite label from its projected indicator scores -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw.Score

open MeasureTheory Filter Set Recovery.Separation.Transfer
open scoped Classical Topology

variable {A : Type*}

def wins (p : A → ℝ) (i : A) : Prop :=
  1 / 2 < p i ∧ ∀ j, j ≠ i → p j ≤ 1 / 2

/-- Select the sole score above one half. A fixed label covers the
cases with several such scores or with none. -/
def pick (fallback : A) (p : A → ℝ) : A :=
  if h : ∃ i, wins p i then h.choose else fallback

private theorem pick_of_wins (fallback : A) {p : A → ℝ} {i : A} (hi : wins p i) :
    pick fallback p = i := by
  have he : ∃ i, wins p i := ⟨i,hi⟩
  simp only [pick, dite_eq_left he]
  by_contra h
  exact (not_lt_of_ge (hi.2 he.choose h)) he.choose_spec.1

private theorem pick_eq (fallback : A) (p : A → ℝ) (i : A) :
    pick fallback p = i ↔ wins p i ∨ (¬ ∃ j, wins p j) ∧ fallback = i := by
  by_cases he : ∃ j, wins p j
  · constructor
    · simp only [pick, dite_eq_left he]
      intro h
      exact Or.inl (h ▸ he.choose_spec)
    rintro (hi | h)
    · exact pick_of_wins fallback hi
    · exact (h.1 he).elim
  have hi : ¬ wins p i := fun h => he ⟨i,h⟩
  simp [pick, he, hi]

theorem pick_fiber {Ω : Type*} {m : MeasurableSpace Ω} [Fintype A]
    (fallback : A) (p : Ω → A → ℝ) (hp : ∀ i, Measurable[m] (fun x => p x i)) (i : A) :
    MeasurableSet[m] ((fun x => pick fallback (p x)) ⁻¹' {i}) := by
  let _ : MeasurableSpace Ω := m
  have hwin (j : A) : MeasurableSet {x | wins (p x) j} := by
    have he : {x | wins (p x) j} = ((fun x => p x j) ⁻¹' Ioi (1/2)) ∩
        ⋂ k : {k : A // k ≠ j}, (fun x => p x k.val) ⁻¹' Iic (1/2) := by
      ext x
      simp only [wins, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, mem_Iic, mem_iInter,
        Subtype.forall]
    rw [he]
    exact (hp j measurableSet_Ioi).inter (MeasurableSet.iInter fun k => hp k.val measurableSet_Iic)
  have he : (fun x => pick fallback (p x)) ⁻¹' {i} =
      {x | wins (p x) i} ∪ ((⋃ j, {x | wins (p x) j})ᶜ ∩ {x : Ω | fallback = i}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, pick_eq, mem_union, mem_inter_iff, mem_compl_iff,
      mem_iUnion, mem_ofPred_eq]
  rw [he]
  exact (hwin i).union ((MeasurableSet.iUnion hwin).compl.inter
    (MeasurableSet.const (fallback = i)))

private theorem pick_error [Fintype A] [DecidableEq A] (fallback : A) (p : A → ℝ) (a i : A) :
    (flag i (pick fallback p) - flag i a)^2 ≤ 4 * ∑ j, (p j - flag j a)^2 := by
  have hchoose (h : ∀ j, |p j - flag j a| < 1/2) : pick fallback p = a := by
    apply pick_of_wins fallback
    have h₁ := (abs_lt.mp (h a)).1
    simp only [flag,ite_true] at h₁
    refine ⟨by linarith only [h₁], fun j hj => ?_⟩
    have h₂ := (abs_lt.mp (h j)).2
    simpa only [flag,Ne.symm hj,ite_false,sub_zero] using h₂.le
  by_cases h : pick fallback p = a
  · rw [h,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨j,hj⟩ : ∃ j, 1/2 ≤ |p j - flag j a| := by
    by_contra hn
    apply h (hchoose fun j => ?_)
    exact lt_of_not_ge fun h => hn ⟨j,h⟩
  have hsq := (sq_le_sq₀ (by norm_num : 0 ≤ (1/2 : ℝ)) (abs_nonneg (p j - flag j a))).mpr hj
  rw [sq_abs] at hsq
  have hsum := Finset.single_le_sum (f := fun j => (p j - flag j a)^2)
    (fun k _ => sq_nonneg (p k - flag k a)) (Finset.mem_univ j)
  have hflag : (flag i (pick fallback p) - flag i a)^2 ≤ 1 := by
    unfold flag
    split_ifs <;> norm_num
  nlinarith only [hflag,hsq,hsum]

/-- Mean-square convergence of all the projected indicator scores
passes to the indicator of the selected finite label. -/
theorem pick_square {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsFiniteMeasure ρ]
    [Fintype A] [DecidableEq A] (fallback : A) {p : ℕ → Ξ → A → ℝ} {a : Ξ → A}
    (hp : ∀ n j, Measurable (fun x => p n x j))
    (h : ∀ j, Square ρ (fun n x => p n x j) (fun x => flag j (a x))) (i : A) :
    Square ρ (fun n x => flag i (pick fallback (p n x))) (fun x => flag i (a x)) := by
  have hv (n : ℕ) : MemLp (fun x => flag i (pick fallback (p n x))) 2 ρ := by
    have hm : Measurable (fun x => flag i (pick fallback (p n x))) :=
      Measurable.ite (pick_fiber fallback (p n) (hp n) i) measurable_const measurable_const
    refine MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    unfold flag
    split_ifs <;> norm_num
  refine ⟨(h i).fixed,hv,?_⟩
  have hg (n : ℕ) (j : A) : Integrable (fun x => (p n x j - flag j (a x))^2) ρ :=
    (((h j).varying n).sub (h j).fixed).integrable_sq
  have ht : Tendsto (fun n => 4 * ∑ j, ∫ x, (p n x j - flag j (a x))^2 ∂ρ)
      atTop (𝓝 0) := by
    have hs := tendsto_finsetSum Finset.univ (fun j _ => (h j).limit)
    simpa only [Finset.sum_const_zero,mul_zero] using hs.const_mul (4 : ℝ)
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) ht
  rw [← integral_finsetSum _ (fun j _ => hg n j), ← integral_const_mul]
  exact integral_mono ((hv n).sub (h i).fixed).integrable_sq
    ((integrable_finsetSum _ fun j _ => hg n j).const_mul _) fun x => pick_error fallback (p n x) (a x) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw.Score
end
