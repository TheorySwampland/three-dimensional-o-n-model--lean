module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Section

/-! Products of normal functionals have their usual integrated
sections. Rectangles determine the product and give symmetry under
exchange of the two coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.N

open Filter MeasureTheory Network
open scoped Topology

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]

private def equalizer (μ ν : N Ω) : Submodule ℝ (Table.Map Ω) where
  carrier := {f | eval Ω μ f = eval Ω ν f}
  zero_mem' := (map_zero _).trans (map_zero _).symm
  add_mem' := by
    intro f g hf hg
    change eval Ω μ (f+g) = eval Ω ν (f+g)
    rw [map_add,map_add,hf,hg]
  smul_mem' := by
    intro c f hf
    change eval Ω μ (c • f) = eval Ω ν (c • f)
    rw [map_smul,map_smul,hf]

theorem ext_of_generator {μ ν : N Ω} {S : Set (Set Ω)}
    (hgen : ‹MeasurableSpace Ω› = MeasurableSpace.generateFrom S) (hS : IsPiSystem S)
    (hu : eval Ω μ (test MeasurableSet.univ) = eval Ω ν (test MeasurableSet.univ))
    (hs : ∀ s ∈ S, ∀ h : MeasurableSet s, eval Ω μ (test h) = eval Ω ν (test h)) :
    μ = ν := by
  have he : Stable (equalizer μ ν) := by
    intro f g C hf hb ht
    exact tendsto_nhds_unique (bounded_convergence μ hb ht)
      ((bounded_convergence ν hb ht).congr fun n => Eq.symm (hf n))
  exact N.ext fun f => determine (equalizer μ ν) he hgen hS hu hs f

theorem ext_rect {μ ν : N (Ω × Λ)}
    (h : ∀ (s : Set Ω) (t : Set Λ) (hs : MeasurableSet s) (ht : MeasurableSet t),
      eval _ μ (test (hs.prod ht)) = eval _ ν (test (hs.prod ht))) : μ = ν := by
  refine ext_of_generator generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · simpa only [Set.univ_prod_univ] using h Set.univ Set.univ .univ .univ
  · rintro _ ⟨s,hs,t,ht,rfl⟩ _
    exact h s t hs ht

def right (ν : N Λ) : N Ω →L[ℝ] N (Ω × Λ) :=
  transfer _ (normal_average ν)

theorem eval_right (μ : N Ω) (ν : N Λ) (f : Table.Map (Ω × Λ)) :
    eval _ (right ν μ) f = eval _ μ (average ν f) := rfl

theorem norm_right_le (Ω : Type) [MeasurableSpace Ω] (ν : N Λ) :
    ‖right (Ω := Ω) ν‖ ≤ ‖ν‖ :=
  (norm_transfer_le _ _).trans (norm_average_le ν Ω)

def product : N Ω →L[ℝ] N Λ →L[ℝ] N (Ω × Λ) :=
  ContinuousLinearMap.flip <| LinearMap.mkContinuous
    { toFun := right
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro μ
        apply N.ext
        intro f
        rw [_root_.add_apply,map_add,_root_.add_apply,eval_right,eval_right,eval_right,
          ← map_add]
        apply congrArg (eval Ω μ)
        apply Table.ext
        intro x
        rw [average_apply,map_add]
        rfl
      map_smul' := by
        intro c a
        apply ContinuousLinearMap.ext
        intro μ
        apply N.ext
        intro f
        rw [RingHom.id_apply,_root_.smul_apply,map_smul,_root_.smul_apply,eval_right,
          eval_right,← map_smul]
        apply congrArg (eval Ω μ)
        apply Table.ext
        intro x
        rw [average_apply,map_smul]
        rfl }
    1 (fun ν => (norm_right_le Ω ν).trans_eq (one_mul _).symm)

theorem eval_product (μ : N Ω) (ν : N Λ) (f : Table.Map (Ω × Λ)) :
    eval _ (product μ ν) f = eval _ μ (average ν f) := rfl

theorem norm_product_le (μ : N Ω) (ν : N Λ) : ‖product μ ν‖ ≤ ‖μ‖ * ‖ν‖ :=
  ((right ν).le_of_opNorm_le (norm_right_le Ω ν) μ).trans_eq (mul_comm _ _)

theorem product_dirac (x : Ω) (y : Λ) : product (dirac x) (dirac y) = dirac (x,y) := by
  apply N.ext
  intro f
  rw [eval_product,eval_dirac,average_apply,eval_dirac,slice_apply,eval_dirac]

theorem product_factor (μ : N Ω) (ν : N Λ) {s : Set Ω} {t : Set Λ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    eval _ (product μ ν) (test (hs.prod ht)) = eval _ μ (test hs) * eval _ ν (test ht) := by
  have he : average ν (test (hs.prod ht)) = eval _ ν (test ht) • test hs := by
    apply Table.ext
    intro x
    change average _ _ _ = eval _ ν (test ht) * test hs x
    rw [average_apply,slice_prod hs ht,map_smul,smul_eq_mul,mul_comm]
  rw [eval_product,he,map_smul,smul_eq_mul,mul_comm]

theorem product_swap (μ : N Ω) (ν : N Λ) :
    push Prod.swap (fun _ => 1) measurable_swap measurable_const zero_le_one
      (fun _ => abs_one.le) (product μ ν) = product ν μ := by
  apply ext_rect
  intro t s ht hs
  have he : pull Prod.swap (fun _ => 1) measurable_swap measurable_const zero_le_one
      (fun _ => abs_one.le) (test (ht.prod hs)) = test (hs.prod ht) := by
    apply Table.ext
    rintro ⟨x,y⟩
    have hm : (x,y).swap ∈ t ×ˢ s ↔ (x,y) ∈ s ×ˢ t := And.comm
    rw [pull_apply,one_mul,test_apply,test_apply]
    by_cases h : (x,y) ∈ s ×ˢ t
    · rw [Set.indicator_of_mem (hm.mpr h),Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hm.mp h),Set.indicator_of_notMem h]
  rw [eval_push,he,product_factor μ ν hs ht,product_factor ν μ ht hs,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.N
end
