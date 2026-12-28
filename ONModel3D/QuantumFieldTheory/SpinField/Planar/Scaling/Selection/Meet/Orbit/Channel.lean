module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Column
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The reverse step on a finite coarse report is fixed by the
actual block channel. The averaging matrix uses the fine marginal on
the union of the ancestors, allowing arbitrary fine correlations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading

open Reference Finset MeasureTheory
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Tests A E} {p q : Letters A} {b : ℕ}

namespace Sample

variable (Q : Sample B q)

theorem average_empty (x : ↥(∅ : Finset Site) → A) (f : E) :
    Q.average ∅ x f = Q.law f := by
  have he : event ∅ x = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    change (∅ : Finset Site).restrict (π := fun _ : Site => A) y = x
    funext i
    exact (notMem_empty _ i.property).elim
  have hm : mark q (measurable_event ∅ x) = mark q MeasurableSet.univ := by
    exact (congrArg (fun s : {S : Set (Site → A) // MeasurableSet S} =>
      mark q s.property) (show (⟨_,measurable_event ∅ x⟩ : {S : Set (Site → A) // MeasurableSet S}) =
        ⟨_,MeasurableSet.univ⟩ from Subtype.ext he))
  change (entries q ∅ x)⁻¹ * ⟪mark q (measurable_event ∅ x),Q.embed f⟫ = _
  rw [hm,empty,inv_one,one_mul]
  rfl

theorem localize_law (S : Finset Site) (f : E) : Q.law (Q.localize S f) = Q.law f := by
  let x : ↥(∅ : Finset Site) → A := fun i => (notMem_empty _ i.property).elim
  have hf (g : E) : Q.average ∅ x (Q.localize ∅ g) = Q.law g := by
    rw [Q.localize_apply,projection,Q.average_expand (show (∅ : Finset Site) ⊆ ∅ from le_rfl)]
    exact Q.average_empty _ _
  rw [← hf (Q.localize S f),Q.localize_small (empty_subset S),hf]

theorem total_average (S : Finset Site) (f : E) :
    ∑ x, entries q S x * Q.average S x f = Q.law f := by
  refine Eq.trans ?_ (Q.localize_law S f)
  rw [localize_apply,projection,Tests.expand,map_sum]
  exact sum_congr rfl fun x _ => by rw [map_smul,Q.law_word,smul_eq_mul,mul_comm]

end Sample

namespace Reverse

variable (K : Channel b A) (q : Letters A) (S : Finset Site)

def joint (x : ↥(K.support S) → A) (y : ↥S → A) :=
  entries q (K.support S) x * (K.block S x).mass y

omit [MeasurableSingletonClass A] in
theorem joint_nonneg (x : ↥(K.support S) → A) (y : ↥S → A) :
    0 ≤ joint K q S x y :=
  mul_nonneg measureReal_nonneg ((K.block S x).positive y).le

omit [MeasurableSingletonClass A] in
theorem fine (x : ↥(K.support S) → A) :
    ∑ y, joint K q S x y = entries q (K.support S) x := by
  unfold joint
  rw [← mul_sum,(K.block S x).total,mul_one]

theorem coarse (y : ↥S → A) :
    ∑ x, joint K q S x y = entries (K.push q) S y := (K.update q S y).symm

def average (Q : Sample B q) (y : ↥S → A) : E →L[ℝ] ℝ :=
  (entries (K.push q) S y)⁻¹ •
    ∑ x, joint K q S x y • Q.average (K.support S) x

variable {q} (Q : Sample B q) {K}
    (h : K.push q = p) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Tests A F} (R : Sample D p)

include h R

theorem pair (y : ↥S → A) (f : E) :
    entries p S y * average K q S Q y f =
      ∑ x, joint K q S x y * Q.average (K.support S) x f := by
  rw [average,h,_root_.smul_apply,_root_.sum_apply,smul_eq_mul,
    mul_inv_cancel_left₀ (R.positive S y).ne']
  exact sum_congr rfl fun _ _ => rfl

theorem one (y : ↥S → A) : average K q S Q y B.one = 1 := by
  apply mul_left_cancel₀ (R.positive S y).ne'
  rw [pair S Q h R y,mul_one]
  simp only [Q.average_one,mul_one,coarse,h]

theorem law (f : E) :
    ∑ y, entries p S y * average K q S Q y f = Q.law f := by
  simp_rw [pair S Q h R]
  rw [sum_comm]
  simp_rw [← sum_mul,fine]
  exact Q.total_average _ _

theorem jensen (y : ↥S → A) (f : E) :
    entries p S y * average K q S Q y f ^ 2 ≤
      ∑ x, joint K q S x y * Q.average (K.support S) x f ^ 2 := by
  let t := average K q S Q y f
  let a := fun x => Q.average (K.support S) x f
  have he : ∑ x, joint K q S x y * a x = entries p S y * t := (pair S Q h R y f).symm
  have hz : 0 ≤ ∑ x, (joint K q S x y * a x ^ 2 -
      2 * t * (joint K q S x y * a x) + t^2 * joint K q S x y) := by
    refine sum_nonneg fun x _ => ?_
    exact (mul_nonneg (joint_nonneg K q S x y) (sq_nonneg (a x - t))).trans_eq (by ring)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,he,coarse,h] at hz
  change entries p S y * t ^ 2 ≤ ∑ x, joint K q S x y * a x ^ 2
  linarith only [hz]

theorem square (f : E) :
    ∑ y, entries p S y * average K q S Q y f ^ 2 ≤ ‖Q.embed f‖ ^ 2 := by
  refine (sum_le_sum fun y _ => jensen S Q h R y f).trans ?_
  rw [sum_comm]
  simp_rw [← sum_mul,fine]
  exact Q.projection_bound _ _

end Reverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading
