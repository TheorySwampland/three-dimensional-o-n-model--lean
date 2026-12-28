module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Longitudinal
public import ONModel3D.StatisticalMechanics.Cylinder.Laplace.Ratio
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Entropy
import Mathlib.Tactic

/-! The loss in the mean axial projection under a spherical source is bounded by a constant divided by the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Shape (Phi Phi_eq Phi_pos)
open Filter
open scoped Topology

namespace Angle

def first {N : ℕ+} (x : Spin N) := x.val 0

theorem continuous_first (N : ℕ+) : Continuous (first (N := N)) :=
  (EuclideanSpace.proj 0).continuous.comp continuous_subtypeVal

def signal (N : ℕ+) (t : ℝ) := (sphereLaw N).tilted fun x => t * first x

instance (N : ℕ+) (t : ℝ) : IsProbabilityMeasure (signal N t) :=
  isProbabilityMeasure_tilted
    (((continuous_first N).const_mul t).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))

def mean (N : ℕ+) (t : ℝ) := ∫ x, first x ∂signal N t

theorem log_deriv (N : ℕ+) (t : ℝ) :
    HasDerivAt (fun t => Real.log (Phi N t)) (mean N t) t := by
  have hd : HasDerivAt (Phi N)
      (∫ x : Spin N, first x * Real.exp (t * first x) ∂sphereLaw N) t := by
    unfold Phi
    simpa only [first, ContinuousMap.coe_mk, one_mul] using
      PhaseDiagram.Laplace.hasDerivAt_integral (sphereLaw N)
        ⟨fun _ => 1, continuous_const⟩ ⟨first, continuous_first N⟩ t
  refine (hd.log (Phi_pos N t).ne').congr_deriv ?_
  rw [mean, signal, integral_tilted, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul, Phi, first]
  ring

theorem bound (N : ℕ+) (t : ℝ) : |mean N t| ≤ 1 := by
  rw [mean, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
  exact .of_forall fun x => (PiLp.norm_apply_le x.val 0).trans_eq (norm_eq_of_mem_sphere x)

theorem angular_loss (N : ℕ+) (t : ℝ) :
    t * (1 - mean N t) ≤ 2 * Real.log (Laplace.b N (t * (1/2)) / Laplace.b N t) := by
  have h := PhaseDiagram.Quenched.logTilt_sub_le_integral_sub (sphereLaw N)
    ((continuous_first N).const_mul t) ((continuous_first N).const_mul (t * (1/2)))
  change Real.log (Phi N t) - Real.log (Phi N (t*(1/2))) ≤
    ∫ x, t * first x - t*(1/2) * first x ∂signal N t at h
  simp only [← sub_mul, integral_const_mul] at h
  rw [Phi_eq, Phi_eq, Real.log_mul (Real.exp_ne_zero _) (Laplace.b_pos _ _).ne',
    Real.log_mul (Real.exp_ne_zero _) (Laplace.b_pos _ _).ne', Real.log_exp, Real.log_exp] at h
  rw [Real.log_div (Laplace.b_pos _ _).ne' (Laplace.b_pos _ _).ne', mean]
  linarith

theorem uniform (N : ℕ+) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t * (1 - mean N t) ≤ C := by
  let q := 1 / (1/2 : ℝ) ^ Shape.d N
  have h := Laplace.ratio N tendsto_id (tendsto_const_nhds (x := (1/2:ℝ))) (by norm_num)
  obtain ⟨A,hA⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (lt_add_one q)))
  refine ⟨1 + |2*A| + |2*Real.log (q+1)|, by positivity, fun t ht => ?_⟩
  rcases le_total t A with h' | h'
  · have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (bound N t)).1 ht
    linarith [le_abs_self (2*A), abs_nonneg (2 * Real.log (q+1))]
  · have h1 := Real.log_le_log (div_pos (Laplace.b_pos _ _) (Laplace.b_pos _ _)) (hA t h').le
    simp only [id_eq] at h1
    refine (angular_loss N t).trans ?_
    linarith [le_abs_self (2 * Real.log (q+1)), abs_nonneg (2*A)]

end Angle


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
