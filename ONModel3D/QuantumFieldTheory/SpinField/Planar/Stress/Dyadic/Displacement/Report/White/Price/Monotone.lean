module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Expectation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Positive
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Monotonicity of the first variation in precision
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Filter MeasureTheory ProbabilityTheory
open Gaussian (Table law likelihood)
open scoped Topology

variable {I : Type} [Fintype I] {K : Set ℝ} {F G : ℝ → Table I → ℝ} {a b t : ℝ}

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

namespace Experiment

variable (P : Experiment Ω I) {U : Ω → ℝ}

variable [DecidableEq I] {d : ℝ}

def slope (d t : ℝ) := ∑ i, sign P.selector i * P.value d (P.column i) t

def curvature (d t : ℝ) := ∑ i, sign P.selector i *
  ∑ j, sign P.selector j * ∫ z, P.contribution d (P.column i) j t z ∂law I

omit [DecidableEq I] in
theorem point_nonneg (hd : -1 ≤ d) (t : ℝ) (z : Table I) :
    0 ≤ ∑ i, sign P.selector i * ∑ j, sign P.selector j *
      P.contribution d (P.column i) j t z := by
  have hh := form_sum hd (P.mass_pos t z) (P.positive t z) (sign P.selector)
  refine (mul_nonneg (Real.rpow_nonneg (P.mass_pos t z).le d) hh).trans_eq ?_
  simp only [Finset.mul_sum,contribution,point,pair,Matrix.of_apply]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [DecidableEq I] in
theorem curvature_nonneg (hd : -1 ≤ d) (t : ℝ) : 0 ≤ P.curvature d t := by
  let f (i j : I) (z : Table I) := sign P.selector j * P.contribution d (P.column i) j t z
  have hf (i j : I) (_ : j ∈ Finset.univ) : Integrable (f i j) (law I) :=
    ((P.contribution_tame (K := {t}) isCompact_singleton d (P.continuous_column i) j).integrable (Set.mem_singleton _)).const_mul _
  have hg (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun z => sign P.selector i * ∑ j, f i j z) (law I) :=
    (integrable_finsetSum _ (hf i)).const_mul _
  have he : 0 ≤ ∫ z, ∑ i, sign P.selector i * ∑ j, f i j z ∂law I :=
    integral_nonneg fun z => P.point_nonneg hd t z
  rw [integral_finsetSum _ hg] at he
  refine he.trans_eq ?_
  unfold curvature
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,integral_finsetSum _ (hf i)]
  simp only [f,integral_const_mul]

theorem slope_derivative (d t : ℝ) :
    HasDerivAt (P.slope d) (speed t * P.curvature d t) t := by
  have hh (i : I) (_ : i ∈ Finset.univ) :=
    (P.derivative d (P.continuous_column i) t).const_mul (sign P.selector i)
  refine (HasDerivAt.fun_sum hh).congr_deriv ?_
  unfold curvature
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem slope_mono (hd : -1 ≤ d) : MonotoneOn (P.slope d) (Set.Icc 0 (Real.pi/2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ => (P.slope_derivative d x).continuousAt.continuousWithinAt)
    (fun x _ => (P.slope_derivative d x).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_)
  rw [(P.slope_derivative d x).deriv]
  exact mul_nonneg (speed_nonneg (interior_subset hx)) (P.curvature_nonneg hd x)

omit [DecidableEq I] in
theorem unit_contribution (d : ℝ) (i : I) (t : ℝ) (z : Table I) :
    P.contribution d 1 i t z =
      (d+1)*(d+2)/2 * P.square d (P.column i) t z := by
  unfold contribution square
  rw [P.one_attach]
  change P.mass t z ^ d *
    form d (P.mass t z) (P.mass t z) (P.read (P.column i) t z)
      (P.read (P.column i) t z) = _
  rw [form_unit _ _ _ (P.mass_pos t z)]
  ring

theorem total_derivative (d t : ℝ) :
    HasDerivAt (P.value d 1) (speed t * ((d+1)*(d+2)/2) * P.slope d t) t := by
  refine (P.derivative d (U := 1) continuous_const t).congr_deriv ?_
  rw [slope,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [P.unit_contribution,integral_const_mul]
  unfold value
  ring

theorem middle_le (hd : -1 ≤ d) :
    P.value d 1 (Real.pi/4) ≤ max (P.value d 1 0) (P.value d 1 (Real.pi/2)) := by
  have hs := P.slope_mono hd
  have hm : Real.pi/4 ∈ Set.Icc (0:ℝ) (Real.pi/2) :=
    ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩
  have hc : 0 ≤ (d+1)*(d+2)/2 :=
    div_nonneg (mul_nonneg (by linarith only [hd]) (by linarith only [hd])) (by norm_num)
  rcases le_total 0 (P.slope d (Real.pi/4)) with h|h
  · have hx : MonotoneOn (P.value d 1) (Set.Icc (Real.pi/4) (Real.pi/2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ => (P.total_derivative d x).continuousAt.continuousWithinAt)
        (fun x _ => (P.total_derivative d x).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      have he : x ∈ Set.Icc (Real.pi/4) (Real.pi/2) := interior_subset hx
      have hx' : x ∈ Set.Icc 0 (Real.pi/2) := ⟨hm.1.trans he.1,he.2⟩
      rw [(P.total_derivative d x).deriv]
      exact mul_nonneg (mul_nonneg (speed_nonneg hx') hc) (h.trans (hs hm hx' he.1))
    exact (hx ⟨le_rfl,hm.2⟩ ⟨hm.2,le_rfl⟩ hm.2).trans (le_max_right _ _)
  · have hx : AntitoneOn (P.value d 1) (Set.Icc 0 (Real.pi/4)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x _ => (P.total_derivative d x).continuousAt.continuousWithinAt)
        (fun x _ => (P.total_derivative d x).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      have he : x ∈ Set.Icc 0 (Real.pi/4) := interior_subset hx
      have hx' : x ∈ Set.Icc 0 (Real.pi/2) := ⟨he.1,he.2.trans hm.2⟩
      rw [(P.total_derivative d x).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (speed_nonneg hx') hc)
        ((hs hx' hm he.2).trans h)
    exact (hx ⟨le_rfl,hm.1⟩ ⟨hm.1,le_rfl⟩ hm.1).trans (le_max_left _ _)

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
