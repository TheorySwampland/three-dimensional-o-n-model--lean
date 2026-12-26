module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Gaussian
import Mathlib.Tactic

/-! Time-linear projections of the Gaussian array. Orthogonality in the time
index suffices for independence of entire spatial vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}
variable [Fintype ι]

open scoped NNReal ENNReal

/-- Apply one row of scalar time weights separately to every coordinate. -/
def row (q : Fin m → ℝ) (W : Sample m ι) (i : ι) := ∑ j, q j * W j i

/-- The coordinate of the weighted sum as a continuous linear functional. -/
def form (q : Fin m → ℝ) (i : ι) : Sample m ι →L[ℝ] ℝ where
  toFun W := row q W i
  map_add' U W := by simp [row,mul_add,sum_add_distrib]
  map_smul' c W := by simp [row,mul_left_comm _ c, Finset.mul_sum]
  cont := by unfold row; fun_prop

omit [Fintype ι] in
theorem continuous_row (q : Fin m → ℝ) : Continuous (row (ι := ι) q) :=
  continuous_pi fun i => (form q i).continuous

theorem gaussian_row (q : Fin m → ℝ) : HasGaussianLaw (row q) (law m ι Δ) := by
  have h := (gaussian_law m ι Δ).map_fun (ContinuousLinearMap.pi (form q))
  exact h

theorem row_mean (q : Fin m → ℝ) (i : ι) :
    (∫ W, row q W i ∂law m ι Δ) = 0 := by
  have hi (j) : Integrable (fun W : Sample m ι => q j * W j i) (law m ι Δ) :=
    (scalar_law Δ j i).hasGaussianLaw.integrable.const_mul _
  unfold row
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine sum_eq_zero fun j _ => ?_
  rw [integral_const_mul,(scalar_law Δ j i).integral_eq,integral_id_gaussianReal,mul_zero]

theorem cov_row [DecidableEq ι] (hΔ : 0 < Δ) (q p : Fin m → ℝ) (i k : ι) :
    cov[fun W => row q W i, fun W => row p W k; law m ι Δ] =
      (∑ j, q j * p j) * (if i = k then Δ else 0) := by
  have hm (q : Fin m → ℝ) (i : ι) (j : Fin m) :
      MemLp (fun W => q j * W j i) 2 (law m ι Δ) :=
    (scalar_law Δ j i).hasGaussianLaw.memLp_two.const_mul _
  unfold row
  rw [covariance_fun_sum_fun_sum (hm q i) (hm p k),sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single j]
  · rw [covariance_const_mul_left,covariance_const_mul_right,cov_increment hΔ,ite_eq_left rfl,
      mul_assoc]
  · exact fun l _ hl => by rw [covariance_const_mul_left,covariance_const_mul_right,
      cov_increment hΔ,ite_eq_right (Ne.symm hl),mul_zero,mul_zero]
  simp

variable [DecidableEq ι]

theorem map_row (hΔ : 0 < Δ) (q : Fin m → ℝ) :
    (law m ι Δ).map (row q) = step ι ((∑ j, q j^2)*Δ) := by
  have hg : HasGaussianLaw (fun W i => row q W i) (law m ι Δ) := gaussian_row q
  have hi : iIndepFun (fun i W => row q W i) (law m ι Δ) :=
    hg.iIndepFun_of_covariance_eq_zero fun i k hik => by
      rw [cov_row hΔ,ite_eq_right hik,mul_zero]
  refine (hi.map_fun_eq_pi_map (fun i => (hg.eval i).aemeasurable)).trans ?_
  unfold step
  congr 1
  ext1 i
  have hx : HasGaussianLaw (fun W => row q W i) (law m ι Δ) := hg.eval i
  rw [hx.map_eq_gaussianReal,row_mean,← covariance_self hx.aemeasurable,cov_row hΔ,
    ite_eq_left rfl]
  simp only [sq]

theorem indep_row {κ : Type} [Fintype κ] (hΔ : 0 < Δ)
    (p : κ → Fin m → ℝ) (s : κ → ι) (q : Fin m → ℝ)
    (h : ∀ k, ∑ j, p k j * q j = 0) :
    IndepFun (fun W k => row (p k) W (s k)) (row q) (law m ι Δ) := by
  have hj := (gaussian_law m ι Δ).map_fun ((ContinuousLinearMap.pi
    (fun k => form (p k) (s k))).prod (ContinuousLinearMap.pi (form q)))
  have he : HasGaussianLaw (fun W => (fun k => row (p k) W (s k), fun i => row q W i))
      (law m ι Δ) := by
    exact hj
  refine he.indepFun_of_covariance_eval (fun k i => ?_)
  rw [cov_row hΔ,h k,zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
