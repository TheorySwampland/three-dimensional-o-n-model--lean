module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.TimePhase
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! A first energy moment suffices to differentiate the scalar time-translation matrix element. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical.Rotation (EnergyPoint)
open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace Topology

theorem diagonalKernel_deriv {σ : Measure EnergyPoint} (u : Lp ℂ 2 σ)
    (h : Integrable (fun z => z.1 * ‖u z‖ ^ 2) σ) :
    HasDerivAt (fun s : ℝ => ⟪u,timePhase s u⟫_ℂ)
      (Complex.I * Complex.ofReal (∫ z, z.1 * ‖u z‖ ^ 2 ∂σ)) 0 := by
  let F (s : ℝ) (z : EnergyPoint) : ℂ := timePhaseSymbol s z * (‖u z‖ : ℂ) ^ 2
  let D (s : ℝ) (z : EnergyPoint) : ℂ := Complex.I * ((z.1 : ℂ) * F s z)
  have hm (s : ℝ) : AEStronglyMeasurable (F s) σ := by
    have hs : Continuous (timePhaseSymbol s) := by unfold timePhaseSymbol; fun_prop
    exact hs.aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u).norm).pow 2)
  have hn (s : ℝ) (z : EnergyPoint) : ‖F s z‖ = ‖u z‖ ^ 2 := by
    simp only [F,norm_mul,norm_timePhaseSymbol,one_mul,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
  have hi : Integrable (F 0) σ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).mono'
      (hm 0) (.of_forall fun z => (hn 0 z).le)
  have hmD (s : ℝ) : AEStronglyMeasurable (D s) σ := by
    have hh : Continuous (fun z : EnergyPoint => (z.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact (hh.aestronglyMeasurable.mul (hm s)).const_mul _
  have hb (s : ℝ) (z : EnergyPoint) : ‖D s z‖ ≤ ‖z.1 * ‖u z‖ ^ 2‖ := by
    dsimp only [D]
    rw [norm_mul,Complex.norm_I,one_mul,norm_mul,Complex.norm_real,hn,norm_mul,
      Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
  have hd (z : EnergyPoint) (s : ℝ) : HasDerivAt (fun t => F t z) (D s z) s := by
    convert ((((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).mul_const
      (z.1 : ℂ)).cexp.mul_const ((‖u z‖ : ℂ) ^ 2)) using 1 <;>
      simp [D,F,timePhaseSymbol]
    ring
  have hc (s : ℝ) : ⟪u,timePhase s u⟫_ℂ = ∫ z, F s z ∂σ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [timePhase_apply s u] with z hz
    rw [RCLike.inner_apply,hz,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  have he : (∫ z, D 0 z ∂σ) = Complex.I * Complex.ofReal (∫ z, z.1 * ‖u z‖ ^ 2 ∂σ) := by
    rw [← integral_complex_ofReal,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [D,F,timePhaseSymbol,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul,
      Complex.ofReal_mul,Complex.ofReal_pow]
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (s := Set.univ) (x₀ := (0 : ℝ)) univ_mem (.of_forall hm) hi (hmD 0)
    (.of_forall fun z t _ => hb t z) h.norm (.of_forall fun z t _ => hd z t)).2
  simpa only [← hc,he] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
