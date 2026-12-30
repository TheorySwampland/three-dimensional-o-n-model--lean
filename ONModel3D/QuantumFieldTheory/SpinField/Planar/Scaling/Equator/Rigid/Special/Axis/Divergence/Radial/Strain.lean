module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Column
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! The divergence of a tensor of orbits smeared with a test is the tensor
smeared with the derivatives of the test. The coefficients are real for the
components which are real in Minkowski space. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open MeasureTheory Set Filter
open Turn (Event)
open Probe (Clock)
open Local (cool cool_add spread ahead)
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {f : ℝ × Plane → E}

/-- The derivative of the translations on an orbit. -/
theorem Orbit.translate_derivative (hf : Orbit C V f) (h : Clock C Ω) (hV : Shifts C V) {b : ℝ} (hb : 0 < b)
    {y₀ : E} {y : Fin 2 → E} (h₀ : HasDerivAt (fun s : ℝ => f (b+s,0)) y₀ 0)
    (h₁ : ∀ i, HasDerivAt (fun s : ℝ => f (b,EuclideanSpace.single i s)) (y i) 0) (e : Event) :
    HasDerivAt (fun s : ℝ => translate C V (s • e) (f (b,0))) (e.1 • (-Complex.I) • y₀ + ∑ i, e.2 i • y i) 0 := by
  let c := b/2
  have hc : 0 < c := half_pos hb
  let z₀ : ℂ := (c:ℂ)*Complex.I
  have hz₀ : 0 < z₀.im := by simpa [z₀] using hc
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hC : HasDerivAt C (deriv C z₀) z₀ :=
    ((h.differentiable z₀ hz₀).differentiableAt (ho.mem_nhds hz₀)).hasDerivAt
  let g (u : Plane) := f (c,u)
  have hg : HasFDerivAt g (fderiv ℝ g 0) 0 := by
    have hs := ((hf.smooth h hV).contDiffAt (upper_open.mem_nhds (show ((c,0) : ℝ × Plane) ∈ upper from hc))).differentiableAt
      (by simp)
    exact (hs.comp (0 : Plane) (by fun_prop : DifferentiableAt ℝ (fun u : Plane => (c,u)) 0)).hasFDerivAt
  let G := fderiv ℝ g 0
  have hmove (s : ℝ) (hs : 0 ≤ s) (u : Plane) : f (c+s,u) = cool C s (g u) := by
    have hm := hf.moves (c,u) hc s hs 0
    rw [add_zero,hV.zero] at hm
    exact hm
  have hplane (u : Plane) (b : ℝ) (hb : 0 < b) : f (b,u) = V u (f (b,0)) := by
    have hm := hf.moves (b,0) hb 0 le_rfl u
    have h₂ : cool C 0 = 1 := by simp [cool,h.zero]
    rw [add_zero,zero_add,h₂] at hm
    exact hm
  have hcc : c + c = b := add_halves b
  have e₀ : deriv C z₀ (g 0) = (-Complex.I) • y₀ := by
    have h₂ : HasDerivAt (fun s : ℝ => C (((s:ℂ)+c)*Complex.I) (g 0)) (Complex.I • deriv C z₀ (g 0)) 0 := by
      have h₃ : HasDerivAt (fun s : ℝ => ((s:ℂ)+c)*Complex.I) Complex.I 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).add_const (c:ℂ)).mul_const Complex.I
      have h₄ : HasDerivAt C (deriv C z₀) ((((0:ℝ):ℂ)+c)*Complex.I) := by simpa [z₀] using hC
      exact ((((ContinuousLinearMap.apply ℂ E (g 0)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ)
        (h₄.scomp (0:ℝ) h₃))).congr_deriv (by simp)
    have h₃ : (fun s : ℝ => f (b+s,0)) =ᶠ[𝓝 0] fun s : ℝ => C (((s:ℂ)+c)*Complex.I) (g 0) := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hc)] with s hs
      have hs' : 0 ≤ s + c := by have : -c < s := hs; linarith
      have h₄ := hmove (s+c) hs' 0
      rw [show c+(s+c) = b+s by rw [← hcc]; ring] at h₄
      rw [h₄,cool]
      push_cast
      rfl
    have h₄ := (h₀.congr_of_eventuallyEq h₃.symm).unique h₂
    rw [h₄,smul_smul]
    simp
  have e₁ (i : Fin 2) : C z₀ (G (EuclideanSpace.single i 1)) = y i := by
    have h₂ : HasDerivAt (fun s : ℝ => C z₀ (g (EuclideanSpace.single i s))) (C z₀ (G (EuclideanSpace.single i 1))) 0 := by
      have h₃ : HasDerivAt (fun s : ℝ => (s • EuclideanSpace.single i 1 : Plane)) (EuclideanSpace.single i 1) 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).smul_const (EuclideanSpace.single i (1:ℝ))
      have h₄ : HasFDerivAt g G ((0:ℝ) • EuclideanSpace.single i 1 : Plane) := by rw [zero_smul]; exact hg
      have h₅ := ((C z₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) (h₄.comp_hasDerivAt (0:ℝ) h₃)
      refine h₅.congr_of_eventuallyEq (.of_forall fun s => ?_)
      have h₆ : EuclideanSpace.single i s = (s • EuclideanSpace.single i 1 : Plane) := by
        ext l
        simp [PiLp.single_apply]
      simp only [Function.comp_apply,h₆]
      rfl
    refine (h₂.congr_of_eventuallyEq (.of_forall fun s => ?_)).unique (h₁ i)
    have h₃ := hmove c hc.le (EuclideanSpace.single i s)
    rw [hcc] at h₃
    exact h₃
  have hfull : HasDerivAt (fun s : ℝ => C ((s*e.1:ℝ) + z₀) (g (s • e.2)))
      (e.1 • deriv C z₀ (g 0) + C z₀ (G e.2)) 0 := by
    have h₂ : HasDerivAt (fun s : ℝ => ((s*e.1:ℝ):ℂ) + z₀) (e.1:ℂ) 0 := by
      have h₃ := ((hasDerivAt_id (0:ℝ)).mul_const e.1).ofReal_comp.add_const z₀
      simpa using h₃
    have h₃ : HasDerivAt C (deriv C z₀) (((0*e.1:ℝ):ℂ) + z₀) := by simpa using hC
    have h₄ := h₃.scomp (0:ℝ) h₂
    have h₅ : HasDerivAt (fun s : ℝ => g (s • e.2)) (G e.2) 0 := by
      have h₆ : HasDerivAt (fun s : ℝ => s • e.2) e.2 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const e.2
      have h₇ : HasFDerivAt g G ((0:ℝ) • e.2) := by rw [zero_smul]; exact hg
      exact h₇.comp_hasDerivAt (0:ℝ) h₆
    have h₈ := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) h₄
    refine (h₈.clm_apply h₅).congr_deriv ?_
    simp
  have hsum : C z₀ (G e.2) = ∑ i, e.2 i • y i := by
    have h₂ : e.2 = ∑ i, e.2 i • (EuclideanSpace.single i 1 : Plane) := by
      ext l
      fin_cases l <;> simp [Fin.sum_univ_two]
    conv_lhs => rw [h₂,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,← e₁ i,← Complex.coe_smul,map_smul,Complex.coe_smul]
  rw [e₀,hsum] at hfull
  refine hfull.congr_of_eventuallyEq (.of_forall fun s => ?_)
  have h₂ := hmove c hc.le (s • e.2)
  rw [hcc,hplane _ b hb] at h₂
  change C ((s*e.1:ℝ):ℂ) (V (s • e.2) (f (b,0))) = _
  rw [h₂,cool]
  exact (DFunLike.congr_fun (h.add (z := ((s*e.1:ℝ):ℂ)) (w := z₀) (by simp) hz₀.le) _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end
