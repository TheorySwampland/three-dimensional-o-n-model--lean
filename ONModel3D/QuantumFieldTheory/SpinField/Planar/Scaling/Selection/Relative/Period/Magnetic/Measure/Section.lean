module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Determine

/-! Integrating one coordinate of a bounded Borel table against
a normal functional gives a bounded Borel table on the remaining
parameter space, even when the section map is not norm measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.N

open Filter MeasureTheory Network
open scoped Topology

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]

theorem norm_pair (μ : N Ω) (f : Table.Map Ω) : ‖eval Ω μ f‖ ≤ ‖μ‖ * ‖f‖ :=
  (eval Ω μ).le_opNorm f

def slice (x : Ω) : Table.Map (Ω × Λ) →L[ℝ] Table.Map Λ :=
  pull (fun y => (x,y)) (fun _ => 1) (measurable_const.prodMk measurable_id)
    measurable_const zero_le_one (fun _ => abs_one.le)

@[simp] theorem slice_apply (x : Ω) (f : Table.Map (Ω × Λ)) (y : Λ) :
    slice x f y = f (x,y) := by rw [slice,pull_apply,one_mul]

theorem slice_bound (x : Ω) (f : Table.Map (Ω × Λ)) : ‖slice x f‖ ≤ ‖f‖ := by
  refine (Table.norm_le (norm_nonneg _)).mpr fun y => ?_
  rw [slice_apply]
  exact Table.norm_eval_le _ _

theorem slice_prod {s : Set Ω} {t : Set Λ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (x : Ω) : slice x (test (hs.prod ht)) = test hs x • test ht := by
  apply Table.ext
  intro y
  change slice x _ y = test hs x * test ht y
  rw [slice_apply]
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> simp [test_apply,hx,hy]

variable (ν : N Λ)

private def readable (Ω : Type) [MeasurableSpace Ω] : Submodule ℝ (Table.Map (Ω × Λ)) where
  carrier := {f | Measurable fun x => eval Λ ν (slice x f)}
  zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero]; exact measurable_const
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq,map_add]
    exact Measurable.add hf hg
  smul_mem' := by
    intro a f hf
    simp only [Set.mem_ofPred_eq,map_smul,smul_eq_mul]
    exact Measurable.const_mul hf _

theorem measurable_averages (f : Table.Map (Ω × Λ)) :
    Measurable fun x => eval Λ ν (slice x f) := by
  have hr : Stable (readable ν Ω) := by
    intro u g C hu hC ht
    refine measurable_of_tendsto_metrizable
      (f := fun n x => eval Λ ν (slice x (u n))) (fun n => hu n)
      (tendsto_pi_nhds.mpr fun x => ?_)
    apply bounded_convergence ν (C := C)
    · exact fun n => (slice_bound _ _).trans (hC n)
    · intro y
      simp only [slice_apply]
      exact ht (x,y)
  have he (s : Set Ω) (t : Set Λ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      test (hs.prod ht) ∈ readable ν Ω := by
    change Measurable fun x => eval Λ ν (slice x (test (hs.prod ht)))
    simp only [slice_prod hs ht,map_smul,smul_eq_mul]
    exact (Table.measurable (test hs)).mul_const _
  refine determine (readable ν Ω) hr generateFrom_prod.symm isPiSystem_prod ?_ ?_ f
  · simpa only [Set.univ_prod_univ] using he Set.univ Set.univ .univ .univ
  · rintro _ ⟨s,hs,t,ht,rfl⟩ _
    exact he s t hs ht

def avgTable (f : Table.Map (Ω × Λ)) : Table.Map Ω :=
  Table.ofBound (fun x => eval Λ ν (slice x f)) (measurable_averages ν f) (‖ν‖ * ‖f‖)
    fun x => (norm_pair _ _).trans (mul_le_mul_of_nonneg_left (slice_bound x f) (norm_nonneg _))

theorem avgTable_bound (f : Table.Map (Ω × Λ)) : ‖avgTable ν f‖ ≤ ‖ν‖ * ‖f‖ :=
  (Table.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun x =>
    (norm_pair ν (slice x f)).trans (mul_le_mul_of_nonneg_left (slice_bound x f) (norm_nonneg _))

def average : Table.Map (Ω × Λ) →L[ℝ] Table.Map Ω :=
  LinearMap.mkContinuous
    { toFun := avgTable ν
      map_add' := fun f g => Table.ext fun x =>
        map_add ((eval Λ ν).comp (slice x)) f g
      map_smul' := fun c f => Table.ext fun x =>
        map_smul ((eval Λ ν).comp (slice x)) c f }
    ‖ν‖ (avgTable_bound ν)

@[simp] theorem average_apply (f : Table.Map (Ω × Λ)) (x : Ω) :
    average ν f x = eval Λ ν (slice x f) := rfl

theorem norm_average_le (Ω : Type) [MeasurableSpace Ω] : ‖average (Ω := Ω) ν‖ ≤ ‖ν‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (avgTable_bound ν)

theorem normal_average (μ : N Ω) : (eval Ω μ).comp (average ν) ∈ normal (Ω × Λ) := by
  intro u C hC hu ht
  apply μ.property _ (‖ν‖ * C) (mul_nonneg (norm_nonneg _) hC)
  · exact fun n => (average ν).le_of_opNorm_le_of_le (norm_average_le ν Ω) (hu n)
  intro x
  apply ν.property (fun n => slice x (u n)) C hC (fun n => (slice_bound _ _).trans (hu n))
  intro y
  simp only [slice_apply]
  exact ht (x,y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.N
end
