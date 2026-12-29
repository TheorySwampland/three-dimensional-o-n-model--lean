module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Code.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Approximation.Rectangle
public import UniqueCFT.Field.Spectrum.Gram

/-! Products of one function of each slot span the square-integrable
functions of the two conditional records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Filter MeasureTheory Set

variable {C X : Type*} [MeasurableSpace C] [MeasurableSpace X]

/-- The product of a function of the first and a function of the second slot. -/
def pairFun (F H : C × X → ℝ) (z : C × (Fin 2 → X)) : ℂ :=
  ((F (z.1,z.2 0) * H (z.1,z.2 1) : ℝ) : ℂ)

theorem measurable_slot (i : Fin 2) : Measurable fun z : C × (Fin 2 → X) => (z.1,z.2 i) :=
  measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)

theorem pairFun_memLp (q : Measure (C × (Fin 2 → X))) [IsFiniteMeasure q] {F H : C × X → ℝ}
    (hF : Measurable F) (hH : Measurable H) (bF : ∀ z, |F z| ≤ 1) (bH : ∀ z, |H z| ≤ 1) :
    MemLp (pairFun F H) 2 q := by
  refine MemLp.of_bound (Complex.measurable_ofReal.comp ((hF.comp (measurable_slot 0)).mul
    (hH.comp (measurable_slot 1)))).aestronglyMeasurable 1 (.of_forall fun z => ?_)
  rw [pairFun,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (bH _)).trans (bF _)

private def spread (z : C × (Fin 2 → X)) : (C × X) × (C × X) := ((z.1,z.2 0),(z.1,z.2 1))

private def gather (z : (C × X) × (C × X)) : C × (Fin 2 → X) := (z.1.1,![z.1.2,z.2.2])

private theorem measurable_spread : Measurable (spread (C := C) (X := X)) :=
  (measurable_slot 0).prodMk (measurable_slot 1)

private theorem measurable_gather : Measurable (gather (C := C) (X := X)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun i => ?_)
  fin_cases i
  · exact measurable_snd.comp measurable_fst
  · exact measurable_snd.comp measurable_snd

omit [MeasurableSpace C] [MeasurableSpace X] in
private theorem gather_spread (z : C × (Fin 2 → X)) : gather (spread z) = z := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The indicator of an event. -/
def mark {A : Type*} (s : Set A) : A → ℝ := s.indicator fun _ => 1

theorem measurable_mark {A : Type*} [MeasurableSpace A] {s : Set A} (hs : MeasurableSet s) :
    Measurable (mark s) := measurable_const.indicator hs

theorem mark_le {A : Type*} (s : Set A) (z : A) : |mark s z| ≤ 1 := by
  by_cases h : z ∈ s <;> simp [mark,h]

/-- A subspace containing every product of two events is dense. -/
theorem dense_of_marks (q : Measure (C × (Fin 2 → X))) [IsFiniteMeasure q]
    (M : Submodule ℂ (Lp ℂ 2 q))
    (h : ∀ (s t : Set (C × X)) (hs : MeasurableSet s) (ht : MeasurableSet t),
      (pairFun_memLp q (measurable_mark hs) (measurable_mark ht) (mark_le s) (mark_le t)).toLp _ ∈ M) :
    Dense (M : Set (Lp ℂ 2 q)) := by
  let q' := q.map spread
  have hs : MeasurePreserving (spread (C := C) (X := X)) q q' := ⟨measurable_spread,rfl⟩
  have hg : MeasurePreserving (gather (C := C) (X := X)) q' q := by
    refine ⟨measurable_gather,?_⟩
    rw [Measure.map_map measurable_gather measurable_spread]
    have : gather ∘ spread = (id : C × (Fin 2 → X) → _) := funext gather_spread
    rw [this,Measure.map_id]
  let : IsFiniteMeasure q' := Measure.isFiniteMeasure_map q spread
  let T := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) spread hs
  have hsurj : Function.Surjective T := by
    intro f
    refine ⟨Lp.compMeasurePreserving gather hg f,?_⟩
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ hs).trans ?_
    refine (hs.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hg)).trans ?_
    exact .of_forall fun z => congrArg f (gather_spread z)
  have hd := hsurj.denseRange.dense_image T.continuous (dense_rectangleLp q')
  refine hd.mono ?_
  rintro _ ⟨f,hf,rfl⟩
  have hle : (Submodule.span ℂ (range (rectangleLp q'))).map T.toLinearMap ≤ M := by
    rw [Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨R,rfl⟩,rfl⟩
    have he : T (rectangleLp q' R) = (pairFun_memLp q (measurable_mark R.1.property)
        (measurable_mark R.2.property) (mark_le R.1.val) (mark_le R.2.val)).toLp _ := by
      apply Lp.ext
      refine (Lp.coeFn_compMeasurePreserving _ hs).trans ?_
      refine (hs.quasiMeasurePreserving.ae_eq_comp indicatorConstLp_coeFn).trans ?_
      refine EventuallyEq.trans (.of_forall fun z => ?_) (MemLp.coeFn_toLp _).symm
      change (R.1.val ×ˢ R.2.val).indicator (fun _ => (1:ℂ)) (spread z) = pairFun _ _ z
      by_cases h₁ : (z.1,z.2 0) ∈ R.1.val <;> by_cases h₂ : (z.1,z.2 1) ∈ R.2.val <;>
        simp [pairFun,mark,spread,h₁,h₂]
    exact he.symm ▸ h _ _ R.1.property R.2.property
  exact hle ⟨f,hf,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
