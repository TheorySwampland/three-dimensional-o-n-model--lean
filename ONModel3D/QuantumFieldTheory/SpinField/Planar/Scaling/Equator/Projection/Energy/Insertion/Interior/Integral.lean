module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Interior.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Leibniz.Parts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Transfer the holomorphic derivative to the test, one step at
a time and at strictly positive imaginary depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Interior

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open MeasureTheory Filter Complex Set
open scoped ContDiff Topology

variable {n : ℕ} {y : Config 2 n} {t : ℝ} {F : ComplexConfig 2 n → ℂ}
    {g : Config 2 n → ℝ}

theorem integral_deriv (hf : DifferentiableOn ℂ F (forwardTube 2 n)) (hy : ForwardDirection y)
    (ht : 0 < t) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    HasDerivAt (fun v : ℝ => ∫ x, F (approach x y v) * (g x : ℂ))
      (I * ∫ x, fderiv ℝ (fun u => F (approach u y t)) x y * (g x : ℂ)) t := by
  let H (v : ℝ) (x : Config 2 n) := F (approach x y v) * (g x : ℂ)
  let J (x : Config 2 n) := I * fderiv ℝ (fun u => F (approach u y t)) x y * (g x : ℂ)
  have he (x) : fderiv ℝ (fun v => H v x) t =
      (ContinuousLinearMap.toSpanSingletonLIE ℝ ℂ).toLinearIsometry (J x) :=
    ((derivative hf hy ht x).mul_const (g x : ℂ)).hasFDerivAt.fderiv
  have hu : ContDiff ℝ 1 (fun p : ℝ × Config 2 n => approach p.2 y p.1) := by
    simp_rw [approach_eq]
    fun_prop
  have hH : ContDiffOn ℝ 1 H.uncurry (Ioi 0 ×ˢ tsupport g) := by
    intro p hp
    have hh : ContDiffAt ℝ 1 (fun p : ℝ × Config 2 n => F (approach p.2 y p.1)) p :=
      (smooth hf hy hp.1 p.2).comp p hu.contDiffAt
    have hs : ContDiff ℝ 1 (fun p : ℝ × Config 2 n => (g p.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hg.comp contDiff_snd)
    exact (hh.mul hs.contDiffAt).contDiffWithinAt
  have hd := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (f := H)
    (Ioi_mem_nhds ht) hc.isCompact (μ := volume)
    hc.isCompact.measure_lt_top.ne (Set.Subset.refl _) hH
  have h₀ : (fun v => ∫ x in tsupport g, H v x) = fun v => ∫ x, H v x := by
    funext v
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [H,image_eq_zero_of_notMem_tsupport hx]
  have h₁ : (∫ x in tsupport g, J x) =
      I * ∫ x, fderiv ℝ (fun u => F (approach u y t)) x y * (g x : ℂ) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := J) (fun x hx => by simp [J,image_eq_zero_of_notMem_tsupport hx])]
    simp only [J,mul_assoc,integral_const_mul]
  simp_rw [he] at hd
  rw [h₀,LinearIsometry.integral_comp_comm,h₁] at hd
  exact hd

def reading (F : ComplexConfig 2 n → ℂ) (y : Config 2 n) (g : Config 2 n → ℝ)
    (j : ℕ) (t : ℝ) : ℂ :=
  (-I)^j * ∫ x, F (approach x y t) * (jet y j g x : ℂ)

theorem reading_deriv (hf : DifferentiableOn ℂ F (forwardTube 2 n)) (hy : ForwardDirection y)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (j : ℕ) (ht : 0 < t) :
    HasDerivAt (reading F y g j) (reading F y g (j+1) t) t := by
  have hd := integral_deriv hf hy ht ((jet_smooth y hg j).of_le (by simp)) (jet_compact y hc j)
  rw [jet_parts y hg hc j (slice hf hy ht)] at hd
  simpa only [reading,pow_succ,mul_assoc,mul_neg,neg_mul] using! hd.const_mul ((-I)^j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Interior
end
