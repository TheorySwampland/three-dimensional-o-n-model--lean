module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Power.Mode

/-! The peak is the whole projection at the lowest visible
energy. Its overlap with the original state is a strictly
positive sum of squares, also in the degenerate case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Power

open Critical QFTInfra.Foundation QFTInfra.CFT Filter Stress
open Stress.Insertion.Radial
open Stress.Multiple.Expansion
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d p q t : ℝ} {x : Space G Δ}

def peak (b : Modes G Δ p) (x : Space G Δ) (d : ℝ) :=
  ∑ j, if b.degree j = d then b.component x j else 0

theorem peak_eigen (b : Modes G Δ p) (x : Space G Δ) (d : ℝ) :
    Eigen G Δ d (peak b x d) := by
  intro t ht
  rw [peak,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : b.degree j = d
  · rw [ite_eq_left he,b.component_flow ht,he]
  rw [ite_eq_right he,map_zero,smul_zero]

variable {b : Modes G Δ p} {i : Index G Δ p} (h : First b x i)
include h

theorem First.positive : 0 < ⟪x,peak b x (b.degree i)⟫_ℝ := by
  rw [peak,inner_sum]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ i,?_⟩
  · by_cases he : b.degree j = b.degree i
    · rw [ite_eq_left he,Modes.component,real_inner_smul_right,real_inner_comm x,← sq]
      exact sq_nonneg _
    rw [ite_eq_right he,inner_zero_right]
  rw [ite_eq_left rfl,Modes.component,real_inner_smul_right,real_inner_comm x,← sq]
  rw [real_inner_comm]
  exact sq_pos_of_ne_zero h.1

theorem First.limit :
    Tendsto (fun t : ℝ => (t ^ b.degree i)⁻¹ •
      ∑ j, t ^ b.degree j • b.component x j) (𝓝[>] 0) (𝓝 (peak b x (b.degree i))) := by
  simp only [Finset.smul_sum,peak]
  refine tendsto_finsetSum _ fun j _ => ?_
  by_cases he : b.degree j = b.degree i
  · rw [ite_eq_left he]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_smul,he,inv_mul_cancel₀ (Real.rpow_pos_of_pos ht _).ne',one_smul]
  rw [ite_eq_right he]
  by_cases hz : ⟪(b.basis j).val,x⟫_ℝ = 0
  · simp only [Modes.component,hz,zero_smul,smul_zero]
    exact tendsto_const_nhds
  have hp := sub_pos.mpr ((h.2 j hz).lt_of_ne (Ne.symm he))
  have ht := (Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto
  rw [Real.zero_rpow hp.ne'] at ht
  have hl := (ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).smul_const (b.component x j)
  rw [zero_smul] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  rw [Real.rpow_sub ht',smul_smul,div_eq_inv_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Power
end
