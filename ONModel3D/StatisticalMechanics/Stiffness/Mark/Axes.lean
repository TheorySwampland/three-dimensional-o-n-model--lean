module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Action
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle

/-! Two orthogonal unit axes of the internal space. A spin is described by its
component orthogonal to both axes, and by the angle in their plane. A reflection
in the plane moves the angle and preserves the surface measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function MeasureTheory Set
open LeeYang (prior)
open PhaseDiagram (rotateSpin rotateSpin_measurePreserving)
open scoped InnerProductSpace

variable {N : ℕ+}

/-- An ordered pair of orthogonal unit vectors. -/
structure Axes (N : ℕ+) where
  p : SpinSpace N
  q : SpinSpace N
  norm_p : ‖p‖ = 1
  norm_q : ‖q‖ = 1
  orthogonal : ⟪p, q⟫_ℝ = 0

namespace Axes

variable (E : Axes N)

theorem inner_p : ⟪E.p, E.p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, E.norm_p, one_pow]

theorem inner_q : ⟪E.q, E.q⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, E.norm_q, one_pow]

theorem inner_qp : ⟪E.q, E.p⟫_ℝ = 0 := (real_inner_comm _ _).trans E.orthogonal

/-- The component orthogonal to both axes. -/
def base (v : SpinSpace N) : SpinSpace N := v - ⟪E.p, v⟫_ℝ • E.p - ⟪E.q, v⟫_ℝ • E.q

/-- The length of the projection to the plane of the axes. -/
def radius (v : SpinSpace N) : ℝ := Real.sqrt (⟪E.p, v⟫_ℝ ^ 2 + ⟪E.q, v⟫_ℝ ^ 2)

/-- The vector with a given orthogonal component and two given coordinates. -/
def join (v : SpinSpace N) (a b : ℝ) : SpinSpace N := E.base v + a • E.p + b • E.q

theorem p_base (v : SpinSpace N) : ⟪E.p, E.base v⟫_ℝ = 0 := by
  simp only [base, inner_sub_right, real_inner_smul_right, E.inner_p, E.orthogonal]
  ring

theorem q_base (v : SpinSpace N) : ⟪E.q, E.base v⟫_ℝ = 0 := by
  simp only [base, inner_sub_right, real_inner_smul_right, E.inner_q, E.inner_qp]
  ring

theorem p_join (v : SpinSpace N) (a b : ℝ) : ⟪E.p, E.join v a b⟫_ℝ = a := by
  simp only [join, inner_add_right, real_inner_smul_right, E.p_base, E.inner_p, E.orthogonal]
  ring

theorem q_join (v : SpinSpace N) (a b : ℝ) : ⟪E.q, E.join v a b⟫_ℝ = b := by
  simp only [join, inner_add_right, real_inner_smul_right, E.q_base, E.inner_q, E.inner_qp]
  ring

theorem base_join (v : SpinSpace N) (a b : ℝ) : E.base (E.join v a b) = E.base v := by
  have h : E.base (E.join v a b) = E.join v a b - a • E.p - b • E.q := by
    rw [base, p_join, q_join]
  rw [h, join]
  abel

theorem join_self (v : SpinSpace N) : E.join v ⟪E.p, v⟫_ℝ ⟪E.q, v⟫_ℝ = v := by
  rw [join, base]
  abel

theorem radius_nonneg (v : SpinSpace N) : 0 ≤ E.radius v := Real.sqrt_nonneg _

theorem radius_sq (v : SpinSpace N) : E.radius v ^ 2 = ⟪E.p, v⟫_ℝ ^ 2 + ⟪E.q, v⟫_ℝ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem norm_sq_join (v : SpinSpace N) (a b : ℝ) :
    ‖E.join v a b‖ ^ 2 = ‖E.base v‖ ^ 2 + a ^ 2 + b ^ 2 := by
  have h1 : ⟪E.base v, E.p⟫_ℝ = 0 := (real_inner_comm _ _).trans (E.p_base v)
  have h2 : ⟪E.base v, E.q⟫_ℝ = 0 := (real_inner_comm _ _).trans (E.q_base v)
  simp only [← real_inner_self_eq_norm_sq, join, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, E.p_base, E.q_base, h1, h2, E.inner_p, E.inner_q,
    E.orthogonal, E.inner_qp]
  ring

theorem norm_sq_eq (v : SpinSpace N) : ‖v‖ ^ 2 = ‖E.base v‖ ^ 2 + E.radius v ^ 2 := by
  conv_lhs => rw [← E.join_self v]
  rw [norm_sq_join, radius_sq, add_assoc]

theorem radius_le_one (u : Spin N) : E.radius u.val ≤ 1 := by
  have h := E.norm_sq_eq u.val
  rw [norm_eq_of_mem_sphere] at h
  exact (sq_le_one_iff₀ (E.radius_nonneg _)).mp (by linarith only [h, sq_nonneg ‖E.base u.val‖])

theorem norm_join (u : Spin N) {a b : ℝ} (h : a ^ 2 + b ^ 2 = E.radius u.val ^ 2) :
    ‖E.join u.val a b‖ = 1 := by
  have h1 := E.norm_sq_join u.val a b
  have h2 := E.norm_sq_eq u.val
  rw [norm_eq_of_mem_sphere] at h2
  have h3 : ‖E.join u.val a b‖ ^ 2 = 1 := by linarith only [h, h1, h2]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3

/-- The spin with the angle `t` in the plane of the axes. -/
def point (u : Spin N) (t : ℝ) : Spin N :=
  ⟨E.join u.val (E.radius u.val * Real.cos t) (E.radius u.val * Real.sin t), by
    rw [mem_sphere_zero_iff_norm]
    refine E.norm_join u ?_
    linear_combination E.radius u.val ^ 2 * Real.cos_sq_add_sin_sq t⟩

/-- The spin with both coordinates replaced by their absolute values. -/
def fold (u : Spin N) : Spin N :=
  ⟨E.join u.val |⟪E.p, u.val⟫_ℝ| |⟪E.q, u.val⟫_ℝ|, by
    rw [mem_sphere_zero_iff_norm]
    refine E.norm_join u ?_
    rw [sq_abs, sq_abs, E.radius_sq]⟩

theorem continuous_base : Continuous E.base := by
  unfold base
  fun_prop

theorem continuous_radius : Continuous E.radius := by
  unfold radius
  fun_prop

theorem continuous_point_of {X : Type*} [TopologicalSpace X] {g : X → Spin N} {h : X → ℝ}
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x => E.point (g x) (h x) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun x => (g x).val := continuous_subtypeVal.comp hg
  have h2 := E.continuous_radius.comp h1
  exact ((E.continuous_base.comp h1).add ((h2.mul (Real.continuous_cos.comp hh)).smul
    continuous_const)).add ((h2.mul (Real.continuous_sin.comp hh)).smul continuous_const)

theorem continuous_point : Continuous fun x : Spin N × ℝ => E.point x.1 x.2 :=
  E.continuous_point_of continuous_fst continuous_snd

theorem continuous_angle (u : Spin N) : Continuous (E.point u) :=
  E.continuous_point_of continuous_const continuous_id

theorem continuous_fold : Continuous E.fold := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun x : Spin N => x.val := continuous_subtypeVal
  exact ((E.continuous_base.comp h1).add ((continuous_const.inner (𝕜 := ℝ) h1).abs.smul
    continuous_const)).add ((continuous_const.inner (𝕜 := ℝ) h1).abs.smul continuous_const)

theorem fold_eq_of {u w : Spin N} (h0 : E.base u.val = E.base w.val)
    (h1 : |⟪E.p, u.val⟫_ℝ| = |⟪E.p, w.val⟫_ℝ|) (h2 : |⟪E.q, u.val⟫_ℝ| = |⟪E.q, w.val⟫_ℝ|) :
    E.fold u = E.fold w := by
  refine Subtype.ext ?_
  change E.join u.val _ _ = E.join w.val _ _
  rw [join, join, h0, h1, h2]

theorem fold_point (u : Spin N) {t : ℝ} (ht : t ∈ Icc 0 (Real.pi / 2)) :
    E.fold (E.point u t) = E.point u t := by
  refine Subtype.ext ?_
  change E.join (E.point u t).val _ _ = _
  have h0 : (E.point u t).val =
    E.join u.val (E.radius u.val * Real.cos t) (E.radius u.val * Real.sin t) := rfl
  have h1 : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have h2 : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
  rw [h0, p_join, q_join, abs_of_nonneg (mul_nonneg (E.radius_nonneg _) h1),
    abs_of_nonneg (mul_nonneg (E.radius_nonneg _) h2), join, base_join]
  rfl

end Axes

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
