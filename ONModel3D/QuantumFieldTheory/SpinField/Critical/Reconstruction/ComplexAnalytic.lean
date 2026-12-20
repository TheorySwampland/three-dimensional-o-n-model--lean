module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.ComplexTime
import Mathlib.Analysis.Complex.HasPrimitives

/-! Norm holomorphy of the common time semigroup. The spectral
construction supplies norm continuity and holomorphic matrix entries.
Apply the Banach-valued rectangle criterion to those entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open Complex Set MeasureTheory
open scoped InnerProductSpace

private theorem map_wedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set ℂ} {F : ℂ → E} (hc : ContinuousOn F U) (L : E →L[ℂ] ℂ)
    {z w : ℂ} (hz : Rectangle z w ⊆ U) :
    L (wedgeIntegral z w F) = wedgeIntegral z w (fun a => L (F a)) := by
  have hr : ContinuousOn (fun x : ℝ => F (x + z.im * I)) (uIcc z.re w.re) := by
    refine hc.comp (show Continuous (fun x : ℝ => (x : ℂ) + z.im * I) by fun_prop).continuousOn ?_
    intro x hx
    apply hz
    simp [Rectangle,mem_reProdIm,hx]
  have hi : ContinuousOn (fun y : ℝ => F (w.re + y * I)) (uIcc z.im w.im) := by
    refine hc.comp (show Continuous (fun y : ℝ => (w.re : ℂ) + y * I) by fun_prop).continuousOn ?_
    intro y hy
    apply hz
    simp [Rectangle,mem_reProdIm,hy]
  unfold wedgeIntegral
  rw [map_add,map_smul,← L.intervalIntegral_comp_comm (hr.intervalIntegrable (μ := volume)),
    ← L.intervalIntegral_comp_comm (hi.intervalIntegrable (μ := volume))]

theorem differentiable_operator_of_matrix
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Set ℂ} (ho : IsOpen U) (F : ℂ → H →L[ℂ] H) (hc : ContinuousOn F U)
    (hd : ∀ x y : H, DifferentiableOn ℂ (fun z => ⟪x,F z y⟫_ℂ) U) :
    DifferentiableOn ℂ F U := by
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn ho).mp
  refine ⟨?_,hc⟩
  intro z w hz
  have hw : Rectangle w z ⊆ U := by simpa only [Rectangle,uIcc_comm] using hz
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  let L := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)
  change L (wedgeIntegral z w F) = L (-wedgeIntegral w z F)
  rw [map_neg,map_wedge hc L hz,map_wedge hc L hw]
  exact (hd x y).isConservativeOn z w hz

theorem ReflectedSpace.differentiable_complexTime {N : ℕ+} {P : Region} {R : Mirror}
    {M : MomentFamily N} (h : ReflectedSpace M R P) (n : Normal R P) :
    DifferentiableOn ℂ (h.complexTime n) {z : ℂ | 0 < z.re} :=
  differentiable_operator_of_matrix (isOpen_lt continuous_const continuous_re) _
    (h.continuous_complexTime n) (h.differentiable_complexTime_inner n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end
