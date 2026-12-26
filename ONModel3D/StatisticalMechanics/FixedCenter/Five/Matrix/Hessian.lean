module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Derivative
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Square
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The integral of the squared Hessian of the interpolated transport potential.
Differentiating its trace gives the exact weighted square, so a second spectral
decomposition along the segment is unnecessary. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℝ} {L : Matrix ι ι ℝ} {s : ℝ}

/-- The derivative of the displacement expressed at a point on the segment. -/
def slope (L : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ := (1 - L) * (mix L s)⁻¹

/-- The Jacobian of the velocity in the interpolated variables. -/
def hessian (a : ι → ℝ) (L : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ :=
  diagonal a * (1 - L) * (mix L s)⁻¹

theorem hessian_eq_diagonal_mul (a : ι → ℝ) (L : Matrix ι ι ℝ) (s : ℝ) :
    hessian a L s = diagonal a * slope L s := Matrix.mul_assoc _ _ _

theorem hessian_mul_mix (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    hessian a L s * mix L s = diagonal a * (1 - L) :=
  nonsing_inv_mul_cancel_right _ _ (mix_isUnit_det ha hL hs)

theorem hessian_eq_of_mul_mix (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {H : Matrix ι ι ℝ}
    (hH : H * mix L s = diagonal a * (1 - L)) : H = hessian a L s := by
  rw [hessian, ← hH, mul_nonsing_inv_cancel_right _ _ (mix_isUnit_det ha hL hs)]

theorem hessian_isSymm (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : (hessian a L s).IsSymm := by
  have hM := (mix_posDef ha hL hs).isHermitian.isSymm.eq
  rw [transpose_mul, diagonal_transpose] at hM
  have hP : (diagonal a * (1 - L))ᵀ = diagonal a * (1 - L) := by
    rw [Matrix.mul_sub, Matrix.mul_one, transpose_sub, hL.isHermitian.isSymm.eq, diagonal_transpose]
  have hc : (1 - L) * mix L s = mix L s * (1 - L) := by
    simp only [mix, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
    module
  have hu : IsUnit (mix L s)ᵀ.det := by rw [det_transpose]; exact mix_isUnit_det ha hL hs
  apply hessian_eq_of_mul_mix ha hL hs
  rw [hessian, transpose_mul, hP, transpose_nonsing_inv, Matrix.mul_assoc,
    Matrix.mul_assoc, hc, ← Matrix.mul_assoc (diagonal a), ← hM, Matrix.mul_assoc (mix L s)ᵀ,
    nonsing_inv_mul_cancel_left _ _ hu]

theorem hasDerivAt_hessian (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (hessian a L) (hessian a L s * slope L s) s := by
  unfold hessian slope
  simpa only [Matrix.mul_assoc] using!
    (hasDerivAt_inv_mix (mix_isUnit_det ha hL hs)).const_mul (diagonal a * (1 - L))

theorem continuousOn_hessian (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef) :
    ContinuousOn (hessian a L) (Set.Icc 0 1) :=
  fun _ hs => (hasDerivAt_hessian ha hL hs).continuousAt.continuousWithinAt

theorem continuousOn_slope (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef) :
    ContinuousOn (slope L) (Set.Icc 0 1) :=
  continuousOn_const.mul fun _ hs =>
    (hasDerivAt_inv_mix (mix_isUnit_det ha hL hs)).continuousAt.continuousWithinAt

theorem intervalIntegrable_hsSq_hessian (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef) :
    IntervalIntegrable (fun s => hsSq (hessian a L s)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact continuous_hsSq.comp_continuousOn (continuousOn_hessian ha hL)

theorem trace_hessian_sub (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef) :
    (hessian a L 1).trace - (hessian a L 0).trace = ∑ i, a i * (L i i + L⁻¹ i i - 2) := by
  have hu := isUnit_iff_ne_zero.mpr (det_pos ha hL).ne'
  rw [hessian, hessian, mix_zero, mix_one, inv_one, Matrix.mul_one, Matrix.mul_assoc,
    Matrix.sub_mul, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, trace, trace,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [diagonal_mul]
  ring

theorem integral_hsSq_hessian_le (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef)
    (ha1 : ∀ i, a i ≤ 1) :
    (∫ s in (0 : ℝ)..1, hsSq (hessian a L s)) ≤ ∑ i, a i * (L i i + L⁻¹ i i - 2) := by
  let g := fun s => trace (hessian a L s * slope L s)
  have hg : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuous_id.matrix_trace.comp_continuousOn
      ((continuousOn_hessian ha hL).mul (continuousOn_slope ha hL))
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => (hessian a L t).trace) (g s) s := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun _ hs => hasDerivAt_trace (hasDerivAt_hessian ha hL hs)
  rw [← trace_hessian_sub ha hL, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg]
  apply intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_hsSq_hessian ha hL) hg
  intro s hs
  have h := hessian_isSymm ha hL hs
  unfold g
  rw [hessian_eq_diagonal_mul] at h ⊢
  exact hsSq_le_trace_mul_of_diagonal ha ha1 h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
