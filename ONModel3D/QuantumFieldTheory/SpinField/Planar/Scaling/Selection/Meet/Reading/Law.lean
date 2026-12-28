module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Sample
public import Mathlib.MeasureTheory.Function.L2Space

/-! The finite reports are genuine marginals of the two letter
laws. A test realization in the current L² space gives the exact
conditional averages, including all nested indicator identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading

open MeasureTheory Reference Asymptotics Filter Finset
open scoped Classical RealInnerProductSpace
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {S T : Finset Site}

/-- A word specifies one measurable event in the full letter law. -/
def event (S : Finset Site) (x : ↥S → A) : Set (Site → A) :=
  cylinder (α := fun _ : Site => A) S {x}

omit [Fintype A] in
theorem measurable_event (S : Finset Site) (x : ↥S → A) : MeasurableSet (event S x) :=
  (measurableSet_singleton x).preimage (Finset.measurable_restrict _)

def project (h : S ⊆ T) (x : ↥T → A) : ↥S → A :=
  Finset.restrict₂ (π := fun _ : Site => A) h x

theorem fiber (μ : Measure (Site → A)) [IsFiniteMeasure μ] (h : S ⊆ T) (x : ↥S → A) :
    (∑ y : ↥T → A with project h y = x, μ.real (event T y)) = μ.real (event S x) := by
  let J := univ.filter (fun y : ↥T → A => project h y = x)
  have he : T.restrict (π := fun _ : Site => A) ⁻¹' (J : Set (↥T → A)) = event S x := by
    ext y
    simp only [Set.mem_preimage,mem_coe,J,mem_filter,mem_univ,true_and,event,mem_cylinder,
      Set.mem_singleton_iff]
    rfl
  exact (sum_measureReal_preimage_singleton (μ := μ) J (f := T.restrict (π := fun _ : Site => A))
    (fun y _ => measurable_event T y)).trans (congrArg μ.real he)

theorem total (q : Letters A) (S : Finset Site) : ∑ x, entries q S x = 1 := by
  have he := sum_measureReal_preimage_singleton (μ := q.toMeasure)
    (univ : Finset (↥S → A)) (f := S.restrict (π := fun _ : Site => A)) (fun y _ => measurable_event S y)
  simp only [coe_univ,Set.preimage_univ,probReal_univ] at he
  exact he

omit [Fintype A] [MeasurableSingletonClass A] in
theorem empty (q : Letters A) (x : ↥(∅ : Finset Site) → A) :
    entries q ∅ x = 1 := by
  have he : event ∅ x = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    change (∅ : Finset Site).restrict (π := fun _ : Site => A) y = x
    funext i
    exact (Finset.notMem_empty _ i.property).elim
  change q.toMeasure.real (event ∅ x) = _
  rw [he,probReal_univ]

/-- Both measures are read on exactly the same table, including all
atoms. The likelihood estimates may therefore charge either side. -/
def record (p q : Letters A) (S : Finset Site) : Pair where
  Ω := ↥S → A
  atoms := univ
  p := entries p S
  q := entries q S
  left _ _ := measureReal_nonneg
  right _ _ := measureReal_nonneg

theorem signed_fiber (p q : Letters A) (h : S ⊆ T) (x : ↥S → A) :
    (∑ y : ↥T → A with project h y = x, (entries p T y - entries q T y)) =
      entries p S x - entries q S x := by
  rw [sum_sub_distrib]
  exact congrArg₂ (· - ·) (fiber p.toMeasure h x) (fiber q.toMeasure h x)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem positive {q : Letters A} {κ : ℝ} (h : Lower q κ) (hκ : 0 < κ)
    (S : Finset Site) (x : ↥S → A) : 0 < entries q S x :=
  (pow_pos hκ _).trans_le (h.entries S x)

def mark (q : Letters A) {B : Set (Site → A)} (h : MeasurableSet B) :
    Lp ℝ 2 q.toMeasure := indicatorConstLp 2 h (measure_ne_top _ _) (1:ℝ)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem overlap (q : Letters A) {B C : Set (Site → A)}
    (h : MeasurableSet B) (k : MeasurableSet C) :
    ⟪mark q h,mark q k⟫ = q.toMeasure.real (B ∩ C) :=
  L2.real_inner_indicatorConstLp_one_indicatorConstLp_one h k

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite partition identities for the actual indicator tests. -/
structure Tests (A : Type) (E : Type*) [Fintype A] [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  one : E
  word : ∀ S : Finset Site, (↥S → A) → E
  split : ∀ (S T : Finset Site) (h : S ⊆ T) x,
    word S x = ∑ y : ↥T → A with project h y = x, word T y

/-- Realization of the tests on the current law. Only the vectors
and their realizations have to agree across the finite supports. -/
structure Sample (B : Tests A E) (q : Letters A) where
  embed : E →L[ℝ] Lp ℝ 2 q.toMeasure
  one : embed B.one = mark q MeasurableSet.univ
  word : ∀ S x, embed (B.word S x) = mark q (measurable_event S x)
  positive : ∀ S x, 0 < entries q S x

namespace Sample

variable {B : Tests A E} {q : Letters A} (Q : Sample B q)

def law : E →L[ℝ] ℝ :=
  (innerSL ℝ (mark q MeasurableSet.univ)).comp Q.embed

def average (T : Finset Site) (y : ↥T → A) : E →L[ℝ] ℝ :=
  (entries q T y)⁻¹ • (innerSL ℝ (mark q (measurable_event T y))).comp Q.embed

theorem law_one : Q.law B.one = 1 := by
  change ⟪mark q MeasurableSet.univ,Q.embed B.one⟫ = _
  rw [Q.one,overlap,Set.univ_inter,probReal_univ]

theorem law_word (S : Finset Site) (x : ↥S → A) :
    Q.law (B.word S x) = entries q S x := by
  change ⟪mark q MeasurableSet.univ,Q.embed (B.word S x)⟫ = _
  rw [Q.word,overlap,Set.univ_inter]
  rfl

theorem average_one (T : Finset Site) (y : ↥T → A) : Q.average T y B.one = 1 := by
  change (entries q T y)⁻¹ * ⟪mark q (measurable_event T y),Q.embed B.one⟫ = _
  rw [Q.one,overlap,Set.inter_univ]
  exact inv_mul_cancel₀ (Q.positive T y).ne'

theorem average_word (S T : Finset Site) (x : ↥S → A) (y : ↥T → A) :
    entries q T y * Q.average T y (B.word S x) =
      (q.toMeasure.restrict (event S x)).real (event T y) := by
  change entries q T y * ((entries q T y)⁻¹ *
    ⟪mark q (measurable_event T y),Q.embed (B.word S x)⟫) = _
  rw [mul_inv_cancel_left₀ (Q.positive T y).ne',Q.word,overlap,
    measureReal_restrict_apply (measurable_event T y)]

theorem known (h : S ⊆ T) (x : ↥S → A) (y : ↥T → A) :
    Q.average T y (B.word S x) = if project h y = x then 1 else 0 := by
  apply mul_left_cancel₀ (Q.positive T y).ne'
  rw [average_word,measureReal_restrict_apply (measurable_event T y)]
  by_cases he : project h y = x
  · have hs : event T y ⊆ event S x := by
      intro z hz
      have hm : T.restrict (π := fun _ : Site => A) z = y := hz
      exact (congrArg (project h) hm).trans he
    rw [Set.inter_eq_self_of_subset_left hs,ite_eq_left he,mul_one]
    rfl
  have hs : Disjoint (event T y) (event S x) := by
    refine Set.disjoint_left.mpr fun z hz hx => he ?_
    have hm : T.restrict (π := fun _ : Site => A) z = y := hz
    exact (congrArg (project h) hm).symm.trans hx
  rw [Set.disjoint_iff_inter_eq_empty.mp hs,measureReal_empty,ite_eq_right he,mul_zero]

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading
