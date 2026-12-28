module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Sector
public import Mathlib.Tactic.LinearCombination

/-! # The three axial projections of a vector primary

For spin one the orthogonal projection onto the kernel of a rotation
generator is its square plus the identity. These projections sum to
one. Positivity makes their ranges pairwise orthogonal and the Lie
bracket gives the action of the face half turn on the third range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {B : Form E} {U : Submodule ℝ E} {m : ℕ}
    {d : ℝ} {x y : E} {i j : Fin 3}

def projection (A : Action E) (i : Fin 3) : Module.End ℝ E := 1 + (A.T i)^2

theorem project_apply (A : Action E) (i : Fin 3) (x : E) :
    projection A i x = x + A.T i (A.T i x) := rfl

theorem sector_axis (h : A.Law) (hu : ∀ i x, x ∈ U → A.T i x ∈ U)
    (i : Fin 3) (hx : x ∈ sector A U m d) : A.T i x ∈ sector A U m d :=
  ⟨hu i x hx.1,isotype_axis h i hx.2⟩

theorem project_mem (h : A.Law) (hu : ∀ i x, x ∈ U → A.T i x ∈ U)
    (i : Fin 3) (x : E) (hx : x ∈ sector A U m d) : projection A i x ∈ sector A U m d :=
  (sector A U m d).add_mem hx (sector_axis h hu i (sector_axis h hu i hx))

theorem sum_project (hs : A.Spin 2 x) : ∑ i, projection A i x = x := by
  norm_num [Grading.Action.Spin, Grading.Action.casimir, Fin.sum_univ_three] at hs
  rw [Fin.sum_univ_three, project_apply, project_apply, project_apply]
  linear_combination (norm := module) -hs

theorem project_self (hx : A.T i x = 0) : projection A i x = x := by
  rw [project_apply,hx,map_zero,add_zero]

theorem project_symm (h : A.Law) (hb : A.Radial B) (i : Fin 3) (x y : E) :
    B (projection A i x) y = B x (projection A i y) := by
  rw [project_apply, project_apply,map_add,LinearMap.add_apply,hb.skew h,hb.skew h,
    neg_neg,map_add]

section Level

variable [FiniteDimensional ℝ U] (h : A.Law) (hb : A.Radial B)
  (hu : ∀ i x, x ∈ U → A.T i x ∈ U)

include h hb hu

theorem project_zero (hx : x ∈ sector A U 2 d) (i : Fin 3) :
    A.T i (projection A i x) = 0 := by
  rw [project_apply,map_add,vector_axis h hb hu hx.1 (mem_sector.mp hx).2.2,add_neg_cancel]

theorem other (hx : x ∈ sector A U 2 d) (hy : A.T j x = 0) (hij : i ≠ j) :
    A.T i (A.T i x) = -x := by
  let b (k : Fin 3) := B (projection A k x) (projection A k x)
  have he : ∑ k, b k = B x x := by
    have hh (k : Fin 3) : b k = B x (projection A k x) := by
      unfold b
      rw [project_symm h hb,project_self (project_zero h hb hu hx k)]
    simp_rw [hh]
    rw [← map_sum, sum_project (mem_sector.mp hx).2.2]
  have hj : b j = B x x := by simp only [b,project_self hy]
  rw [← Finset.add_sum_erase _ b (Finset.mem_univ j),hj] at he
  have hz : ∑ k ∈ Finset.univ.erase j, b k = 0 := by linarith
  have hi : b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => hb.toPositive.nonneg (projection A k x))).mp hz i
      (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ i⟩)
  exact eq_neg_of_add_eq_zero_right (hb.toPositive.zero hi : projection A i x = 0)

theorem face_square (hx : x ∈ sector A U 2 d) (hy : A.T 2 x = 0) :
    (A.T 0 + A.T 1) ((A.T 0 + A.T 1) x) = (-2:ℝ) • x := by
  have h₀ := other h hb hu hx hy (by decide : (0:Fin 3) ≠ 2)
  have h₁ := other h hb hu hx hy (by decide : (1:Fin 3) ≠ 2)
  have hz := h.swap 0 2 (A.T 0 x)
  rw [h₀,map_neg,hy,neg_zero,h.swap 0 2 x,hy,map_zero,zero_add] at hz
  change 0 = A.T 0 (-(A.T 1 x)) + -(A.T 1 (A.T 0 x)) at hz
  rw [map_neg] at hz
  simp only [LinearMap.add_apply,map_add,h₀,h₁]
  linear_combination (norm := module) hz

/-- The half-turn table required by the degree test follows from the two
axis polynomials and the geometric conjugation of the infinitesimal axes. -/
def frame (J S : Space → Module.End ℝ E)
    (hJ : ∀ a, ∀ x ∈ sector A U 2 d, J a x ∈ sector A U 2 d)
    (hS : ∀ a, ∀ x ∈ sector A U 2 d, S a x ∈ sector A U 2 d)
    (hc : ∀ i, ∀ x ∈ sector A U 2 d, S (basis i) x = x + (2:ℝ) • A.T i (A.T i x))
    (hf : ∀ x ∈ sector A U 2 d,
      S face x = x + (A.T 0 + A.T 1) ((A.T 0 + A.T 1) x))
    (hj : ∀ i j x, J (basis i) (A.T j x) =
      if i = j then A.T j (J (basis i) x) else -A.T j (J (basis i) x))
    (hk : ∀ x, J face (A.T 2 x) = -A.T 2 (J face x)) :
    VectorFrame (fun a => (J a).restrict (hJ a)) (fun a => (S a).restrict (hS a)) where
  P j := (projection A j).restrict (project_mem h hu j)
  decompose X := by
    apply Subtype.ext
    have he := (sum_project (mem_sector.mp X.property).2.2).symm
    rw [Fin.sum_univ_three] at he
    exact he
  halfTurn i j X := by
    have hh := project_zero h hb hu X.property j
    have hm := project_mem h hu j _ X.property
    split
    · next he =>
        subst j
        apply Subtype.ext
        change S (basis i) (projection A i X) = projection A i X
        rw [hc i _ hm,hh,map_zero,smul_zero,add_zero]
    · next hne =>
        apply Subtype.ext
        change S (basis i) (projection A j X) = -projection A j X
        rw [hc i _ hm,other h hb hu hm hh hne]
        module
  mirror i j X := by
    apply Subtype.ext
    change J (basis i) (projection A j X) = projection A j (J (basis i) X)
    by_cases he : i = j
    · simp only [project_apply,map_add,hj,ite_eq_left he]
    · simp only [project_apply,map_add,hj,ite_eq_right he,map_neg,neg_neg]
  faceTurn X := by
    apply Subtype.ext
    change S face (projection A 2 X) = -projection A 2 X
    have hm := project_mem h hu 2 _ X.property
    rw [hf _ hm,face_square h hb hu hm (project_zero h hb hu X.property 2)]
    module
  faceMirror X := by
    apply Subtype.ext
    change J face (projection A 2 X) = projection A 2 (J face X)
    simp only [project_apply,map_add,hk,map_neg,neg_neg]

end Level
end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
