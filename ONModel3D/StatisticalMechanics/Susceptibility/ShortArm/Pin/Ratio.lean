module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary.Definition
public import Mathlib.MeasureTheory.Measure.Tilted
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import ONModel3D.StatisticalMechanics.BondTransform
import Mathlib.Tactic

/-! For a single auxiliary spin, the quadratic penalty is invariant
under negation. Pairing the two orientations gives an even observable
whose values agree at the two poles. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pin

open MeasureTheory
open Auxiliary (pin z)
open PhaseDiagram (rotateSpin rotateSpin_measurePreserving)

variable {N : ℕ+}

theorem coord_le (a : Fin N) (s : Spin N) : |s.val a| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le s.val a).trans_eq (norm_eq_of_mem_sphere s)

theorem pin_eq (a : Fin N) (R : ℝ) (s : Spin N) :
    pin a R s = R * ((s.val a)^2 - 1) := by
  rw [pin,Finset.sum_erase_eq_sub (Finset.mem_univ a),← EuclideanSpace.real_norm_sq_eq,
    norm_eq_of_mem_sphere,one_pow]
  ring

theorem continuous_pin (a : Fin N) (R : ℝ) : Continuous (pin a R) := by
  simp_rw [funext (pin_eq a R)]
  exact (((spinCoordinate N a).continuous.pow 2).sub continuous_const).const_mul R

private theorem integrable (a : Fin N) (R u : ℝ) :
    Integrable (fun s : Spin N => Real.exp (pin a R s + u * s.val a)) (sphereLaw N) :=
  ((continuous_pin a R).add ((spinCoordinate N a).continuous.const_mul u)).rexp
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem z_pos (a : Fin N) (R u : ℝ) : 0 < z a R u :=
  integral_exp_pos (integrable a R u)

theorem ratio_le (a : Fin N) (R u : ℝ) : z a R u / z a R 0 ≤ Real.exp |u| := by
  rw [div_le_iff₀ (z_pos a R 0),z,z,← integral_const_mul]
  refine integral_mono (integrable a R u) ((integrable a R 0).const_mul _) fun s => ?_
  dsimp only
  rw [zero_mul,add_zero,Real.exp_add,mul_comm (Real.exp |u|)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (coord_le a s)

theorem z_neg (a : Fin N) (R u : ℝ) : z a R (-u) = z a R u := by
  let U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N := LinearIsometryEquiv.neg ℝ
  rw [z,z,← (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding]
  refine integral_congr_ae (.of_forall fun s => ?_)
  have hs : (rotateSpin U s).val a = -s.val a := rfl
  dsimp only
  rw [pin_eq,pin_eq,hs,neg_sq,neg_mul_neg]

theorem ratio_cosh (a : Fin N) (R u : ℝ) :
    z a R u / z a R 0 =
      ∫ s : Spin N, Real.cosh (u * s.val a) ∂(sphereLaw N).tilted (pin a R) := by
  have hz : z a R 0 = ∫ s, Real.exp (pin a R s) ∂sphereLaw N := by simp [z]
  rw [hz,integral_tilted]
  simp only [smul_eq_mul,div_mul_eq_mul_div,integral_div]
  refine congrArg (· / _) ?_
  calc
    z a R u = (z a R u + z a R (-u))/2 := by rw [z_neg]; ring
    _ = _ := by
      rw [z,z,← integral_add (integrable a R u) (integrable a R (-u)),← integral_div]
      refine integral_congr_ae (.of_forall fun s => ?_)
      simp only [Real.cosh_eq,Real.exp_add,neg_mul]
      ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pin
