module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Data
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Solution

/-! A Picard step is evaluated with any intermediate weight available
on the whole past interval. Compatibility makes the result independent
of that choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale

open Set MeasureTheory Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    {A : Operator E T} {z : ∀ r, T r} {C R : ℝ} {J : Reserve A z C R}
    {X : ∀ r, ℝ → T r} {u v : ℝ → E} {a r s t : ℝ}

def step (A : Operator E T) (z : ∀ r, T r) (u : ℝ → E) (a : ℝ)
    (X : ∀ r, ℝ → T r) (r t : ℝ) : T r :=
  let s := middle u a r t
  z r + ∫ y in (0 : ℝ)..t, A.response r s (X s y) (u y)

theorem integrable_prefix {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hv : Travel v u) (ht : t ∈ Icc (0 : ℝ) 1) {L : ℝ → E →L[ℝ] F}
    (hc : ContinuousOn L (Icc 0 t)) :
    IntervalIntegrable (fun y => L y (u y)) volume 0 t := by
  have hL : ContinuousOn (fun y => L (min y t)) (Icc 0 1) :=
    hc.comp (continuous_id.min continuous_const).continuousOn
      (fun y hy => ⟨le_min hy.1 ht.1, min_le_right y t⟩)
  refine ((hv.integrable_apply hL).mono_set (prefix_subset ht)).congr ?_
  intro y hy
  have hm := uIoc_subset_uIcc hy
  rw [uIcc_of_le ht.1] at hm
  simp only [min_eq_left hm.2]

namespace Piece

theorem step_eq (h : Piece J u a X) (hv : Travel v u) (hs : Window u a s t)
    (hsr : s < r) (hr : r ≤ 1) :
    step A z u a X r t = z r + ∫ y in (0 : ℝ)..t, A.response r s (X s y) (u y) := by
  have hw := hs.raise hsr.le hr
  unfold step
  dsimp only
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hs.time.1] at hy
  exact congrArg (fun L : E →L[ℝ] T r => L (u y)) (h.response_eq (hw.middle_mem.earlier hv hy)
    (hs.earlier hv hy) hw.middle_lt hsr hr)

theorem step_continuous (h : Piece J u a X) (hv : Travel v u) (hw : Window u a r t) :
    ContinuousOn (step A z u a X r) (Icc 0 t) := by
  have hc := h.response hv hw.middle_mem hw.middle_lt hw.weight.2
  have hi := intervalIntegral.continuousOn_primitive_interval'
    (integrable_prefix hv hw.time hc) left_mem_uIcc
  rw [uIcc_of_le hw.time.1] at hi
  exact (continuousOn_const.add hi).congr
    (fun y hy => h.step_eq hv (hw.middle_mem.earlier hv hy) hw.middle_lt hw.weight.2)

theorem step_project [∀ r, CompleteSpace (T r)] (h : Piece J u a X) (hv : Travel v u)
    (hs : Window u a s t) (hsr : s < r) (hr : r ≤ 1) :
    J.project r s (step A z u a X s t) = step A z u a X r t := by
  have hn := (hs.raise hsr.le hr).weight
  have hi := integrable_prefix hv hs.time
    (h.response hv hs.middle_mem hs.middle_lt hs.weight.2)
  rw [h.step_eq hv hs.middle_mem hs.middle_lt hs.weight.2,
    h.step_eq hv hs.middle_mem (hs.middle_lt.trans hsr) hr, map_add,
    J.initial r hn s ⟨hs.weight.1, hsr⟩, ← (J.project r s).intervalIntegral_comp_comm hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hs.time.1] at hy
  exact congrArg (fun L : E →L[ℝ] T r => L (u y))
    (J.output _ hn _ ⟨hs.weight.1, hsr⟩ _ ⟨hs.middle_mem.weight.1, hs.middle_lt⟩ _
      (h.close (hs.middle_mem.earlier hv hy)))

end Piece
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale
end
