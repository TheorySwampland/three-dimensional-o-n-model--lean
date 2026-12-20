module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Half

/-! The reflection cut for a symmetric edge kernel in embedding/polynomial.md,
lines 75–83. Edges are indexed by their positive lattice step. Reflection
reverses the orientation only in the direction normal to the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open Periodic StatMech.FrontierA

variable {X : Type} {k : ℕ} {i : Fin 3} {K : X → X → ℝ}

def edgeProduct (K : X → X → ℝ) (u : DyadicTorus k → X) : ℝ :=
  ∏ x, ∏ j : Fin 3, K (u x) (u (x + isingTorusStep j))

def inside (K : X → X → ℝ) (v : Half k i → X) : ℝ :=
  ∏ x : DyadicTorus k, ∏ j : Fin 3,
    if h : isingTorusInLowerHalf i x ∧ isingTorusInLowerHalf i (x + isingTorusStep j) then
      K (v ⟨x,h.1⟩) (v ⟨x + isingTorusStep j,h.2⟩) else 1

abbrev Cross (k : ℕ) (i : Fin 3) :=
  {e : IsingTorusDirectedEdge 3 k //
    ¬ (isingTorusInLowerHalf i e.1 ↔ isingTorusInLowerHalf i (e.1 + isingTorusStep e.2))}

def foot (e : Cross k i) : Half k i :=
  if hx : isingTorusInLowerHalf i e.val.1 then ⟨e.val.1,hx⟩
  else ⟨isingTorusReflectSite i e.val.1,(isingTorusReflectSite_not_lower_iff i _).mpr hx⟩

theorem continuous_inside [TopologicalSpace X] (hK : Continuous (Function.uncurry K)) :
    Continuous (inside K : (Half k i → X) → ℝ) := by
  unfold inside
  refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun j _ => ?_
  by_cases h : isingTorusInLowerHalf i x ∧ isingTorusInLowerHalf i (x + isingTorusStep j)
  · simp only [dite_eq_left h]
    have hp : Continuous (fun v : Half k i → X => (v ⟨x,h.1⟩, v ⟨x + isingTorusStep j,h.2⟩)) :=
      (continuous_apply _).prodMk (continuous_apply _)
    exact hK.comp hp
  · simp only [dite_eq_right h]
    exact continuous_const

theorem edgeProduct_reflect (hK : ∀ x y, K x y = K y x) (i : Fin 3) (u : DyadicTorus k → X) :
    edgeProduct K (fun x => u (isingTorusReflectSite i x)) = edgeProduct K u := by
  have hr : Function.Bijective (isingTorusReflectSite (k := k) i) :=
    Function.Involutive.bijective (isingTorusReflectSite_involutive i)
  unfold edgeProduct
  conv_lhs => rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst j
    have he := (Equiv.subRight (isingTorusStep (k := k) i)).bijective.comp hr
    refine Eq.trans ?_ (he.prod_comp (fun y => K (u y) (u (y + isingTorusStep i))))
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [Function.comp_apply, Equiv.subRight_apply, sub_add_cancel,
      isingTorusReflectSite_add_step_same]
    exact hK _ _
  · simp only [isingTorusReflectSite_add_step_of_ne i j hji]
    exact hr.prod_comp (fun y => K (u y) (u (y + isingTorusStep j)))

private theorem upper_inside (hK : ∀ x y, K x y = K y x) (i : Fin 3)
    (u : DyadicTorus k → X) :
    inside K (fun x : Half k i => u (isingTorusReflectSite i x.val)) =
      ∏ x, ∏ j : Fin 3,
        if ¬ isingTorusInLowerHalf i x ∧ ¬ isingTorusInLowerHalf i (x + isingTorusStep j)
        then K (u x) (u (x + isingTorusStep j)) else 1 := by
  let G := fun x y => if ¬ isingTorusInLowerHalf i x ∧ ¬ isingTorusInLowerHalf i y then
    K (u x) (u y) else 1
  have hs (x y) : G x y = G y x := by
    simp only [G, and_comm, hK (u x) (u y)]
  refine Eq.trans ?_ (edgeProduct_reflect hs i id)
  simp only [inside, edgeProduct, G, id_eq, isingTorusReflectSite_not_lower_iff,
    not_not, dite_eq_ite]

private theorem cross_value (hK : ∀ x y, K x y = K y x) (u : DyadicTorus k → X)
    (e : Cross k i) :
    K (u (foot e).val) (u (isingTorusReflectSite i (foot e).val)) =
      K (u e.val.1) (u (e.val.1 + isingTorusStep e.val.2)) := by
  rcases e with ⟨⟨x,j⟩,he⟩
  change ¬ (isingTorusInLowerHalf i x ↔ isingTorusInLowerHalf i (x + isingTorusStep j)) at he
  by_cases hx : isingTorusInLowerHalf i x
  · have hy : ¬ isingTorusInLowerHalf i (x + isingTorusStep j) :=
      fun hy => he (iff_of_true hx hy)
    have hr := congrArg (isingTorusReflectSite i)
      ((isingTorus_crossing_reflects_endpoints i j x).1 ⟨hx,hy⟩)
    rw [isingTorusReflectSite_involutive] at hr
    simp only [foot, dite_eq_left hx, hr.symm]
  · have hy : isingTorusInLowerHalf i (x + isingTorusStep j) :=
      by_contra fun hy => he (iff_of_false hx hy)
    have hr := (isingTorus_crossing_reflects_endpoints i j x).2 ⟨hx,hy⟩
    simp only [foot, dite_eq_right hx, isingTorusReflectSite_involutive]
    rw [hr]
    exact hK _ _

private theorem cross_product (hK : ∀ x y, K x y = K y x) (i : Fin 3)
    (u : DyadicTorus k → X) :
    (∏ e : Cross k i, K (u (foot e).val) (u (isingTorusReflectSite i (foot e).val))) =
      ∏ x, ∏ j : Fin 3,
        if ¬ (isingTorusInLowerHalf i x ↔ isingTorusInLowerHalf i (x + isingTorusStep j))
        then K (u x) (u (x + isingTorusStep j)) else 1 := by
  simp_rw [cross_value hK u]
  have h := Fintype.prod_dite (p := fun e : IsingTorusDirectedEdge 3 k =>
    ¬ (isingTorusInLowerHalf i e.1 ↔ isingTorusInLowerHalf i (e.1 + isingTorusStep e.2)))
    (fun e _ => K (u e.1) (u (e.1 + isingTorusStep e.2))) (fun _ _ => 1)
  rw [Fintype.prod_prod_type, Finset.prod_const_one, mul_one] at h
  simpa only [dite_eq_ite] using h.symm

theorem edgeProduct_cut (hK : ∀ x y, K x y = K y x) (i : Fin 3) (u : DyadicTorus k → X) :
    edgeProduct K u =
      inside K (fun x : Half k i => u x.val) *
      inside K (fun x : Half k i => u (isingTorusReflectSite i x.val)) *
      ∏ e : Cross k i, K (u (foot e).val) (u (isingTorusReflectSite i (foot e).val)) := by
  rw [upper_inside hK, cross_product hK]
  unfold edgeProduct inside
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hx : isingTorusInLowerHalf i x <;>
    by_cases hy : isingTorusInLowerHalf i (x + isingTorusStep j) <;> simp [hx,hy]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
