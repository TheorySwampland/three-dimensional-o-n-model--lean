module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Family
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! The parts of a family inside and outside one of its marked spheres. The
chain of the sphere itself is divided. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)

variable {Q E : Type*} [MeasurableSpace Q] [MeasurableSpace E]

theorem measurable_prod_item {f : Q × Item → E}
    (h₁ : Measurable fun q : Q × (Point 2 × Spacing × Fin 2) => f (q.1,.inl q.2))
    (h₂ : Measurable fun q : Q × (Point 2 × Spacing × ℕ) => f (q.1,.inr q.2)) : Measurable f := by
  let e : Q × Item ≃ᵐ (Q × (Point 2 × Spacing × Fin 2)) ⊕ (Q × (Point 2 × Spacing × ℕ)) :=
    MeasurableEquiv.prodSumDistrib _ _ _
  have h : Measurable (f ∘ e.symm) :=
    measurable_fun_sum (by exact h₁) (by exact h₂)
  have he : f = (f ∘ e.symm) ∘ e := by
    funext q
    exact congrArg f (e.symm_apply_apply q).symm
  rw [he]
  exact h.comp e.measurable

/-- A sphere with its center and radius. -/
abbrev Sphere := Point 2 × Spacing

/-- The number of spheres of a chain with radius less than `R`. -/
def below (B : ℝ) (r R : ℝ) (n : ℕ) : ℕ := ((Finset.range (n+1)).filter fun j => r*B^j < R).card

/-- The number of spheres of a chain with radius at most `R`. -/
def within (B : ℝ) (r R : ℝ) (n : ℕ) : ℕ := ((Finset.range (n+1)).filter fun j => r*B^j ≤ R).card

theorem measurable_below (B : ℝ) : Measurable fun q : (ℝ × ℝ) × ℕ => below B q.1.1 q.1.2 q.2 := by
  refine measurable_from_prod_countable_left fun n => ?_
  simp only [below,Finset.card_filter]
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite (measurableSet_lt (measurable_fst.mul_const _) measurable_snd)
    measurable_const measurable_const

theorem measurable_within (B : ℝ) : Measurable fun q : (ℝ × ℝ) × ℕ => within B q.1.1 q.1.2 q.2 := by
  refine measurable_from_prod_countable_left fun n => ?_
  simp only [within,Finset.card_filter]
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite (measurableSet_le (measurable_fst.mul_const _) measurable_snd)
    measurable_const measurable_const

open scoped Classical in
/-- The part of an item inside a sphere. Only a concentric chain is changed. -/
def lowItem (B : ℝ) (q : Sphere) : Item → Item :=
  Sum.map id fun x => if x.1 = q.1 then (x.1,x.2.1,below B x.2.1.val q.2.val x.2.2 - 1) else x

open scoped Classical in
/-- The part of an item outside a sphere. -/
def highItem (B : ℝ) (hB : 0 < B) (q : Sphere) : Item → Item :=
  Sum.map id fun x => if x.1 = q.1 then
    (x.1,⟨x.2.1.val * B^within B x.2.1.val q.2.val x.2.2,mul_pos x.2.1.property (pow_pos hB _)⟩,
      x.2.2 - within B x.2.1.val q.2.val x.2.2) else x

theorem measurable_lowItem (B : ℝ) : Measurable fun q : Sphere × Item => lowItem B q.1 q.2 := by
  refine measurable_prod_item (measurable_inl.comp measurable_snd) (measurable_inr.comp ?_)
  have hc : MeasurableSet {q : Sphere × (Point 2 × Spacing × ℕ) | q.2.1 = q.1.1} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)
  refine Measurable.ite hc ?_ measurable_snd
  have hr : Measurable fun q : Sphere × (Point 2 × Spacing × ℕ) => q.2.2.1.val :=
    measurable_subtypeVal.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hn : Measurable fun q : Sphere × (Point 2 × Spacing × ℕ) => q.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have h : Measurable fun q : Sphere × (Point 2 × Spacing × ℕ) =>
      below B q.2.2.1.val q.1.2.val q.2.2.2 := (measurable_below B).comp
    ((hr.prodMk (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst))).prodMk hn)
  exact (measurable_fst.comp measurable_snd).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_from_nat (f := fun n => n-1)).comp h))

theorem measurable_highItem (B : ℝ) (hB : 0 < B) :
    Measurable fun q : Sphere × Item => highItem B hB q.1 q.2 := by
  refine measurable_prod_item (measurable_inl.comp measurable_snd) (measurable_inr.comp ?_)
  have hc : MeasurableSet {q : Sphere × (Point 2 × Spacing × ℕ) | q.2.1 = q.1.1} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)
  refine Measurable.ite hc ?_ measurable_snd
  have hr : Measurable fun q : Sphere × (Point 2 × Spacing × ℕ) => q.2.2.1.val :=
    measurable_subtypeVal.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hn : Measurable fun q : Sphere × (Point 2 × Spacing × ℕ) => q.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have h : Measurable fun q : Sphere × (Point 2 × Spacing × ℕ) =>
      within B q.2.2.1.val q.1.2.val q.2.2.2 := (measurable_within B).comp
    ((hr.prodMk (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst))).prodMk hn)
  refine (measurable_fst.comp measurable_snd).prodMk (Measurable.prodMk ?_ ?_)
  · exact (hr.mul ((measurable_from_nat (f := fun n => B^n)).comp h)).subtype_mk
  · exact (measurable_from_prod_countable_right (f := fun q : ℕ × ℕ => q.1 - q.2)
      fun _ => measurable_from_nat).comp (hn.prodMk h)

/-- Items which begin inside a sphere. -/
def lowSet : Set (Sphere × Item) :=
  {q | radius (q.2.center - q.1.1) + q.2.first < q.1.2.val}

/-- Items which reach outside a sphere. -/
def highSet (B : ℝ) : Set (Sphere × Item) :=
  {q | q.1.2.val < radius (q.2.center - q.1.1) + q.2.last B}

theorem measurable_offset : Measurable fun q : Sphere × Item => radius (q.2.center - q.1.1) :=
  measurable_radius.comp ((Item.measurable_center.comp measurable_snd).sub
    (measurable_fst.comp measurable_fst))

theorem measurableSet_low : MeasurableSet lowSet :=
  measurableSet_lt (measurable_offset.add (Item.measurable_first.comp measurable_snd))
    (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst))

theorem measurableSet_high (B : ℝ) : MeasurableSet (highSet B) :=
  measurableSet_lt (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst))
    (measurable_offset.add ((Item.measurable_last B).comp measurable_snd))

/-- The part of a family inside one of its marked spheres. -/
def innerPart (B : ℝ) (q : Sphere) (w : Family) : Family := each (lowItem B) q (sift lowSet q w)

/-- The part of a family outside one of its marked spheres. -/
def outerPart (B : ℝ) (hB : 0 < B) (q : Sphere) (w : Family) : Family :=
  each (highItem B hB) q (sift (highSet B) q w)

theorem measurable_innerPart (B : ℝ) : Measurable fun q : Family × Sphere => innerPart B q.2 q.1 :=
  (measurable_each (measurable_lowItem B)).comp
    ((measurable_sift measurableSet_low).prodMk measurable_snd)

theorem measurable_outerPart (B : ℝ) (hB : 0 < B) :
    Measurable fun q : Family × Sphere => outerPart B hB q.2 q.1 :=
  (measurable_each (measurable_highItem B hB)).comp
    ((measurable_sift (measurableSet_high B)).prodMk measurable_snd)

/-- Forget one marked sphere. -/
def unmark (B : ℝ) (hB : 0 < B) (q : Sphere) (w : Family) : Family :=
  join (innerPart B q w) (outerPart B hB q w)

theorem measurable_unmark (B : ℝ) (hB : 0 < B) :
    Measurable fun q : Family × Sphere => unmark B hB q.2 q.1 :=
  measurable_join.comp ((measurable_innerPart B).prodMk (measurable_outerPart B hB))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
