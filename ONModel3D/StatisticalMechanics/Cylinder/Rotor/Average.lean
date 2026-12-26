module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Gaussian
public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Velocity
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A one-plane Gaussian average is a contraction. Its derivative in
the amplitude inserts the squared infinitesimal generator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

open scoped NNReal

variable {v : ℝ≥0} {K t : ℝ}

def average (R : Action N d) (L : ℕ+) (v : ℝ≥0) (i : Axis N) (t : ℝ) : Op d :=
  ∫ x, wave R L i (t*x) ∂gaussianReal 0 v

theorem average_zero (R : Action N d) (L : ℕ+) (v : ℝ≥0) (i : Axis N) :
    average R L v i 0 = 1 := by
  simp [average, wave_zero]

theorem wave_integrable (hR : IsType R) (L : ℕ+) (v : ℝ≥0) (i : Axis N) (t : ℝ) :
    Integrable (fun x => wave R L i (t*x)) (gaussianReal 0 v) :=
  Integrable.of_bound ((continuous_wave hR L i).comp
    (continuous_const.mul continuous_id')).aestronglyMeasurable 1
    (ae_of_all _ fun _ => wave_norm hR L i _)

theorem average_norm (hR : IsType R) (L : ℕ+) (v : ℝ≥0) (i : Axis N) (t : ℝ) :
    ‖average R L v i t‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1)
    (ae_of_all _ fun x => wave_norm hR L i (t*x))).trans ?_
  simp

theorem average_diff (hR : IsType R) (L : ℕ+) (v : ℝ≥0) (i : Axis N) (t : ℝ) :
    let A := Y hR L 0 i
    Integrable (fun x => x • (wave R L i (t*x) * A)) (gaussianReal 0 v) ∧
    HasDerivAt (average R L v i)
      (∫ x, x • (wave R L i (t*x) * A) ∂gaussianReal 0 v) t := by
  let A := Y hR L 0 i
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => wave R L i (t*x)) (F' := fun t x => x • (wave R L i (t*x) * A))
    (s := Set.univ) (bound := fun x => |x| * ‖A‖) univ_mem
    (Eventually.of_forall fun s => (wave_integrable hR L v i s).aestronglyMeasurable)
    (wave_integrable hR L v i t) ?_ ?_ ((integrable_scalar v).abs.mul_const _) ?_
  · exact (continuous_id'.smul (((continuous_wave hR L i).comp
      (continuous_const.mul continuous_id')).mul continuous_const)).aestronglyMeasurable
  · refine ae_of_all _ fun x s _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (abs_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) (wave_norm hR _ _ _)
  · refine ae_of_all _ fun x s _ => ?_
    have he := (wave_deriv hR L i _).scomp s ((hasDerivAt_id' s).mul_const x)
    rw [one_mul] at he
    exact he

theorem average_deriv (hR : IsType R) (L : ℕ+) (hv : v ≠ 0) (i : Axis N) (t : ℝ) :
    HasDerivAt (average R L v i)
      (((v:ℝ)*t) • (average R L v i t * Y hR L 0 i ^ 2)) t := by
  let A := Y hR L 0 i
  let f (x : ℝ) := wave R L i (t*x) * A
  have hi := wave_integrable hR L v i t
  have hf : Integrable f (gaussianReal 0 v) := hi.mul_const A
  have hd (x : ℝ) : HasDerivAt f (t • (f x * A)) x := by
    have he := (wave_deriv hR L i _).scomp x ((hasDerivAt_id' x).const_mul t)
    rw [mul_one] at he
    have hh := he.mul_const A
    rw [op_smul_mul] at hh
    exact hh
  obtain ⟨hx, hx'⟩ := average_diff hR L v i t
  refine hx'.congr_deriv ?_
  rw [parts hv hd hf ((hf.mul_const A).smul t) hx, integral_smul, integral_right hf,
    smul_smul, sq, ← mul_assoc]
  unfold f
  rw [integral_right hi]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
