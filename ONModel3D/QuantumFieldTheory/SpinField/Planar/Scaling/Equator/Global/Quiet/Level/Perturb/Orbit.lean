module

public import UniqueCFT.Conformal.Modular.Covariance
public import UniqueCFT.Analysis.Modular.Algebra
public import UniqueCFT.Analysis.Modular.Polar
import UniqueCFT.Analysis.Modular.Logarithm.Strip
import UniqueCFT.Analysis.Modular.Limit.Truncate
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Elements of an algebra whose modular orbit continues to an entire
operator function. They form a star algebra, stay bounded on horizontal
strips, and half a period takes the adjoint to the modular conjugate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb

open Complex Filter Set
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (smooth smooth_real smooth_differentiable)
open UniqueCFT.Modular.Logarithm (smooth_top)
open scoped Topology ComplexConjugate

/-- Entire functions are determined on the real line. -/
theorem entire_ext {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    {F G : ℂ → B} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ t : ℝ, F t = G t) : F = G := by
  refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun z _ => hF.analyticAt z)
    (fun z _ => hG.analyticAt z) ?_
  have hs : Tendsto (fun n : ℕ => (((1/(n+1) : ℝ)) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => ?_⟩
    · have hc := (continuous_ofReal.tendsto (0:ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [ofReal_zero] at hc
    · exact ofReal_ne_zero.mpr (by positivity)
  exact hs.frequently (.of_forall fun n => h _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {Y Z : ℂ → E →L[ℂ] E}

/-- An entire modular orbit in the algebra. -/
structure Orbit (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (Y : ℂ → E →L[ℂ] E) : Prop where
  entire : Differentiable ℂ Y
  mem : ∀ z, Y z ∈ M
  move : ∀ (t : ℝ) (z : ℂ), Y (z + t) = (unitary (standard h h') t).conjStarAlgEquiv (Y z)

namespace Orbit

theorem const (c : ℂ) : Orbit h h' fun _ => c • 1 where
  entire := differentiable_const _
  mem _ := M.toStarSubalgebra.smul_mem (one_mem M) c
  move t _ := by rw [map_smul, map_one]

theorem mul (hY : Orbit h h' Y) (hZ : Orbit h h' Z) : Orbit h h' fun z => Y z * Z z where
  entire := hY.entire.mul hZ.entire
  mem z := mul_mem (hY.mem z) (hZ.mem z)
  move t z := by rw [hY.move, hZ.move, map_mul]

theorem add (hY : Orbit h h' Y) (hZ : Orbit h h' Z) : Orbit h h' fun z => Y z + Z z where
  entire := hY.entire.add hZ.entire
  mem z := add_mem (hY.mem z) (hZ.mem z)
  move t z := by rw [hY.move, hZ.move, map_add]

theorem adjoint (hY : Orbit h h' Y) : Orbit h h' fun z => star (Y (conj z)) where
  entire z := by
    have hd := (hY.entire (conj z)).hasDerivAt.star_conj
    rw [conj_conj] at hd
    exact hd.differentiableAt
  mem z := star_mem (hY.mem _)
  move t z := by rw [map_add, conj_ofReal, hY.move, map_star]

/-- The value at a real time is moved by the modular group. -/
theorem real (hY : Orbit h h' Y) (t : ℝ) (x : E) :
    Y t (motion (standard h h') t x) = motion (standard h h') t (Y 0 x) := by
  have hm := hY.move t 0
  rw [zero_add] at hm
  rw [hm, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  change unitary _ t (Y 0 ((unitary _ t).symm (unitary _ t x))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem real_vacuum (hY : Orbit h h' Y) (t : ℝ) :
    Y t Ω = motion (standard h h') t (Y 0 Ω) := by
  have hr := hY.real t Ω
  rwa [show motion (standard h h') t Ω = Ω from unitary_vacuum h h' t] at hr

/-- An orbit is bounded on the closed modular strip. -/
theorem bounded (hY : Orbit h h' Y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.im ∈ Icc 0 Real.pi → ‖Y z‖ ≤ C := by
  have hc : ContinuousOn (fun y : ℝ => ‖Y (y * I)‖) (Icc 0 Real.pi) :=
    (hY.entire.continuous.comp (by fun_prop)).norm.continuousOn
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc
  have hb (z : ℂ) (hz : z.im ∈ Icc 0 Real.pi) : ‖Y z‖ ≤ C := by
    have hm := hY.move z.re (z.im * I)
    rw [add_comm, re_add_im] at hm
    rw [hm]
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Y (z.im * I))) fun x => ?_).trans
      (hC ⟨z.im,hz,rfl⟩)
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.norm_map]
    exact ((Y _).le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  exact ⟨C,(norm_nonneg _).trans (hb 0 ⟨le_rfl,Real.pi_pos.le⟩),hb⟩

/-- Half a modular period reflects the adjoint. -/
theorem half (hY : Orbit h h' Y) (t : ℝ) :
    Y (t + Real.pi * I) Ω = polar (standard h h') (motion (standard h h') t (star (Y 0) Ω)) := by
  let T := standard h h'
  have hg : Graph T (Y 0 Ω) (star (Y 0) Ω) := local_graph h h' (hY.mem 0)
  have he (n : ℕ) : (fun z => low T n (Y z Ω)) = fun z => smooth T n z (Y 0 Ω) := by
    refine entire_ext ((low T n).differentiable.comp (hY.entire.clm_apply (differentiable_const Ω)))
      ((smooth_differentiable T n).clm_apply (differentiable_const _)) fun s => ?_
    rw [hY.real_vacuum, motion_low_apply, smooth_real]
  have hl : Tendsto (fun n => low T n (Y (t + Real.pi * I) Ω)) atTop
      (𝓝 (Y (t + Real.pi * I) Ω)) := low_tendsto T _
  refine tendsto_nhds_unique hl ?_
  have hr : Tendsto (fun n => polar T (motion T t (low T n (star (Y 0) Ω)))) atTop
      (𝓝 (polar T (motion T t (star (Y 0) Ω)))) :=
    (((polar T).continuous.comp (motion T t).continuous).tendsto _).comp (low_tendsto T _)
  exact hr.congr fun n => ((congrFun (he n) _).trans (smooth_top hg n t)).symm

end Orbit
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb
