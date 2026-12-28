module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor
public import Mathlib.Topology.Sequences

/-!
# The magnetic unit at the length of a pair

Take the reciprocal of the rounded length as spacing. In this unit the two
ends have distance one in the limit, so their two-point function is two.
The directions need not converge.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {ξ : ℕ → Site}

theorem radius_le_reach (ξ : Site) : radius (displacement ξ) ≤ reach ξ := Nat.le_ceil _

theorem reach_lt (ξ : Site) : (reach ξ : ℝ) < radius (displacement ξ) + 1 :=
  Nat.ceil_lt_add_one (Real.sqrt_nonneg _)

theorem reach_atTop (hξ : Tendsto (fun k => radius (displacement (ξ k))) atTop atTop) :
    Tendsto (fun k => reach (ξ k)) atTop atTop := tendsto_nat_ceil_atTop.comp hξ

theorem radius_atTop (hξ : Tendsto (fun k => reach (ξ k)) atTop atTop) :
    Tendsto (fun k => radius (displacement (ξ k))) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_)
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_natCast_atTop_atTop.comp hξ))
  have h := reach_lt (ξ k)
  change (reach (ξ k) : ℝ) + -1 ≤ _
  linarith only [h]

theorem reach_ratio (hξ : Tendsto (fun k => radius (displacement (ξ k))) atTop atTop) :
    Tendsto (fun k => radius (displacement (ξ k)) / (reach (ξ k) : ℝ)) atTop (𝓝 1) := by
  have h := ((tendsto_nat_ceil_div_atTop (R := ℝ)).comp hξ).inv₀ one_ne_zero
  rw [inv_one] at h
  exact h.congr fun k => inv_div _ _

theorem displacement_direction (ξ : Site) (h : radius (displacement ξ) ≠ 0) :
    displacement ξ = radius (displacement ξ) • direction ξ := by
  rw [direction, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- The endpoint tends to the unit vector in the limiting direction. -/
theorem endpoint_limit (hξ : Tendsto (fun k => radius (displacement (ξ k))) atTop atTop)
    {v : Point 2} (hv : Tendsto (fun k => direction (ξ k)) atTop (𝓝 v)) :
    Tendsto (fun k => position (mesh (reach (ξ k))) (ξ k)) atTop (𝓝 v) := by
  have h := (reach_ratio hξ).smul hv
  rw [one_smul] at h
  refine h.congr' ?_
  filter_upwards [hξ.eventually_gt_atTop 0,
    (reach_atTop hξ).eventually_gt_atTop 0] with k hk hk'
  have he := displacement_direction (ξ k) hk.ne'
  have hp : position (mesh (reach (ξ k))) (ξ k) = (reach (ξ k) : ℝ)⁻¹ • displacement (ξ k) := by
    funext i
    simp only [position, mesh_val hk', displacement, Pi.smul_apply, smul_eq_mul]
  rw [hp]
  conv_rhs => rw [he]
  rw [smul_smul, div_eq_inv_mul]

theorem direction_le (ξ : Site) : ‖direction ξ‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  have hr : 0 ≤ radius (displacement ξ) := Real.sqrt_nonneg _
  change |(radius (displacement ξ))⁻¹ * _| ≤ 1
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hr)]
  exact (mul_le_mul_of_nonneg_left (coordinate_le ξ i) (inv_nonneg.mpr hr)).trans
    inv_mul_le_one

theorem direction_radius {ξ : Site} (h : radius (displacement ξ) ≠ 0) :
    radius (direction ξ) = 1 := by
  have hr : 0 ≤ radius (displacement ξ) := Real.sqrt_nonneg _
  rw [direction, Geometry.radius_smul (inv_nonneg.mpr hr), inv_mul_cancel₀ h]

/-- Directions converge along a subsequence, with a unit vector as limit. -/
theorem direction_subseq (hξ : Tendsto (fun k => radius (displacement (ξ k))) atTop atTop) :
    ∃ v : Point 2, radius v = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => direction (ξ (φ k))) atTop (𝓝 v) := by
  obtain ⟨v, -, φ, hφ, hv⟩ := (isCompact_closedBall (0 : Point 2) 1).tendsto_subseq
    (x := fun k => direction (ξ k)) fun k => mem_closedBall_zero_iff.mpr (direction_le _)
  refine ⟨v, ?_, φ, hφ, hv⟩
  refine tendsto_nhds_unique ((Geometry.continuous_radius.tendsto v).comp hv) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(hξ.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with k hk
  exact (direction_radius (ne_of_gt hk)).symm

theorem twoPoint_sum (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site) :
    twoPoint ν ξ = spinMoment ν ![0, 0] ![0, ξ] + spinMoment ν ![1, 1] ![0, ξ] := by
  have h (i : Fin 2) : Integrable (fun σ : SpinConfiguration 2 => (σ 0).val i * (σ ξ).val i)
      ν.toMeasure := ((coordinate_bounded 0 i).mul (coordinate_bounded ξ i)).integrable ν
  simp only [twoPoint, spinMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) (integral_add (h 0) (h 1))
  refine (PiLp.inner_apply _ _).trans ((Fin.sum_univ_two _).trans ?_)
  exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)

/-- The two-point function of the two ends in their own magnetic unit. -/
theorem unit_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hξ : Tendsto (fun k => radius (displacement (ξ k))) atTop atTop) :
    Tendsto (fun k => (z (mesh (reach (ξ k)))).val ^ 2 * twoPoint ν (ξ k)) atTop (𝓝 2) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨v, hv, φ, hφ, hd⟩ := direction_subseq (hξ.comp hns)
  refine ⟨φ, ?_⟩
  have hξ' := (hξ.comp hns).comp hφ.tendsto_atTop
  have hv' : v ≠ 0 := by
    rintro rfl
    norm_num [radius] at hv
  have hi : Function.Injective ![(0 : Point 2), v] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hp : Tendsto (fun k => position (mesh (reach (ξ (ns (φ k))))) ∘
      ![(0 : Site), ξ (ns (φ k))]) atTop (𝓝 ![0, v]) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    fin_cases i
    · refine tendsto_const_nhds.congr fun k => ?_
      funext j
      simp [position]
    · exact endpoint_limit hξ' hd
  have hm : Vanishing fun k => mesh (reach (ξ (ns (φ k)))) :=
    mesh_vanishing.comp (reach_atTop hξ')
  have hl (i : Fin 2) := spinKernelLimit_of_conformal hν hS h 2 ![i, i] _ hi _ hm _ hp
  have hs := (hl 0).add (hl 1)
  have hk (i : Fin 2) : K 2 ![i, i] ![0, v] = 1 := by
    refine (h.normalization i i 0 v hv'.symm).trans ((ite_eq_left rfl).trans ?_)
    change radius (0 - v) ^ (-2 * Δ) = 1
    rw [zero_sub, Geometry.radius_neg, hv, Real.one_rpow]
  have he := (congrArg₂ (· + ·) (hk 0) (hk 1)).trans one_add_one_eq_two
  refine (hs.mono_right (le_of_eq (congrArg 𝓝 he))).congr fun k => ?_
  rw [twoPoint_sum, mul_add]
  rfl

/-- A uniform lower bound for all displacements of a given large length. -/
theorem unit_lower (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∀ᶠ m : ℕ in atTop, ∀ ξ : Site, reach ξ = m → 1 ≤ (z (mesh m)).val ^ 2 * twoPoint ν ξ := by
  by_contra hn
  obtain ⟨φ, hφ, hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
  push Not at hbad
  choose ξ hr hlt using hbad
  have hξ : Tendsto (fun k => radius (displacement (ξ k))) atTop atTop :=
    radius_atTop (hφ.congr fun k => (hr k).symm)
  obtain ⟨k, hk⟩ := ((unit_pair hν hS h hξ).eventually_const_lt one_lt_two).exists
  rw [hr] at hk
  exact (hlt k).not_gt hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
