module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Odd
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Balance
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Quadrant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The change of the environment during a stay. The coordinates and the mean signs
stay positive, the heights of the first colour decrease and the heights of the
second colour increase, continuity/road.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set
open Color
open Mark (Axes)
open Directional (adjacent)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {x y : Site} {θ : ℝ} {η : SpinConfiguration N}
  {a a' : Site → ℝ}

theorem amplitude_le_one (E : Axes N) (η : SpinConfiguration N) (x : Site) :
    amplitude E.p η x ≤ 1 ∧ amplitude E.q η x ≤ 1 := by
  have h {v : SpinSpace N} (hv : ‖v‖ = 1) : amplitude v η x ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv, one_mul, mem_sphere_zero_iff_norm.mp (η x).property]
  exact ⟨h E.norm_p, h E.norm_q⟩

theorem covered_of_inner (h : η ∈ inner β E) : η ∈ covered E :=
  fun x => ⟨(h x).1.le, (h x).2.1.le⟩

/-- The positive coordinates and mean signs of an inner environment. -/
theorem inner_amplitude (h : η ∈ inner β E) (x : Site) :
    0 < amplitude E.p η x ∧ 0 < amplitude E.q η x :=
  ⟨abs_pos.mpr (h x).1.ne', abs_pos.mpr (h x).2.1.ne'⟩

theorem lively_of_inner (h : η ∈ inner β E) (x : Site) : Lively β E x η :=
  ⟨(inner_amplitude h x).1, (inner_amplitude h x).2, (h x).2.2.1⟩

theorem isInner_p (h : η ∈ inner β E) : Stem.IsInner (amplitude E.p η) :=
  fun x => ⟨(inner_amplitude h x).1, (amplitude_le_one E η x).1⟩

theorem mem_inner (h : η ∈ covered E) (hp : ∀ x, 0 < amplitude E.p η x)
    (hq : ∀ x, 0 < amplitude E.q η x) (hM : ∀ x, 0 < magnet β 0 (amplitude E.p η) x)
    (hN : ∀ x, 0 < magnet β 0 (amplitude E.q η) x) : η ∈ inner β E := fun x => by
  have h1 := coordinate_of_covered h x
  exact ⟨h1.1 ▸ hp x, h1.2 ▸ hq x, hM x, hN x⟩

/-- The two coordinates after a stay which ends inside the quadrant. -/
theorem forward_bounds {b c θ : ℝ} (hb : 0 < b) (hc : 0 < c) (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (h : 0 < b * Real.cos θ - c * Real.sin θ) :
    b * Real.cos θ - c * Real.sin θ ≤ b ∧ c ≤ b * Real.sin θ + c * Real.cos θ := by
  have hs := sin_nonneg_of_quarter hθ
  have hk := cos_pos_of_quarter hθ
  have h1 := Real.cos_le_one θ
  have h2 := Real.sin_sq_add_cos_sq θ
  refine ⟨by nlinarith, ?_⟩
  have h3 : 0 ≤ (b * Real.cos θ - c * Real.sin θ) * Real.sin θ := mul_nonneg h.le hs
  have h4 : 0 ≤ c * (1 - Real.cos θ) := mul_nonneg hc.le (by linarith)
  have h5 : c * Real.cos θ ≤ (b * Real.sin θ + c * Real.cos θ) * Real.cos θ := by
    have h6 : (b * Real.sin θ + c * Real.cos θ) * Real.cos θ - c * Real.cos θ =
        (b * Real.cos θ - c * Real.sin θ) * Real.sin θ + c * (1 - Real.cos θ) +
          c * (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) := by ring
    rw [h2, sub_self, mul_zero, add_zero] at h6
    linarith
  exact le_of_mul_le_mul_right h5 hk

section Forward

variable (hη : η ∈ covered E) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (h : η ∈ ahead E x θ)
include hη hθ h

omit hη in
theorem forward_nonneg : 0 ≤ amplitude E.p η x * Real.sin θ + amplitude E.q η x * Real.cos θ :=
  add_nonneg (mul_nonneg h.1.le (sin_nonneg_of_quarter hθ))
    (mul_nonneg h.2.1.le (cos_pos_of_quarter hθ).le)

theorem covered_forward : swirlAt E x θ η ∈ covered E :=
  swirlAt_covered hη h.2.2.le (forward_nonneg hθ h)

theorem amplitude_p_le (y : Site) :
    amplitude E.p (swirlAt E x θ η) y ≤ amplitude E.p η y := by
  rw [amplitude_p_forward hη h.2.2.le]
  by_cases hy : y = x
  · rw [hy, update_self]
    exact (forward_bounds h.1 h.2.1 hθ h.2.2).1
  · rw [update_of_ne hy]

theorem le_amplitude_q (y : Site) :
    amplitude E.q η y ≤ amplitude E.q (swirlAt E x θ η) y := by
  rw [amplitude_q_forward hη (forward_nonneg hθ h)]
  by_cases hy : y = x
  · rw [hy, update_self]
    exact (forward_bounds h.1 h.2.1 hθ h.2.2).2
  · rw [update_of_ne hy]

end Forward

theorem height_mono (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (h : ∀ x, a x ≤ a' x) (x : Site) :
    height β 0 a x ≤ height β 0 a' x :=
  mul_le_mul (h x) (magnet_mono hβ le_rfl le_rfl ha h x) (magnet_nonneg hβ le_rfl ha x)
    ((ha x).trans (h x))

theorem height_p_forward (hβ : 0 ≤ β) (hη : η ∈ covered E) (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (h : η ∈ ahead E x θ) (y : Site) :
    height β 0 (amplitude E.p (swirlAt E x θ η)) y ≤ height β 0 (amplitude E.p η) y :=
  height_mono hβ (amplitude_nonneg' _ _) (amplitude_p_le hη hθ h) y

theorem height_q_forward (hβ : 0 ≤ β) (hη : η ∈ covered E) (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (h : η ∈ ahead E x θ) (y : Site) :
    height β 0 (amplitude E.q η) y ≤ height β 0 (amplitude E.q (swirlAt E x θ η)) y :=
  height_mono hβ (amplitude_nonneg' _ _) (le_amplitude_q hη hθ h) y

/-- Inner environments stay inner. -/
theorem inner_forward (hβ : 0 < β) (hη : η ∈ inner β E) (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (h : η ∈ ahead E x θ) : swirlAt E x θ η ∈ inner β E := by
  have hc := covered_of_inner hη
  refine mem_inner (covered_forward hc hθ h) (fun y => ?_) (fun y =>
    (inner_amplitude hη y).2.trans_le (le_amplitude_q hc hθ h y)) (fun y => ?_) fun y =>
      (hη y).2.2.2.trans_le (magnet_mono hβ.le le_rfl le_rfl (amplitude_nonneg' _ _)
        (le_amplitude_q hc hθ h) y)
  · rw [amplitude_p_forward hc h.2.2.le]
    by_cases hy : y = x
    · rw [hy, update_self]
      exact h.2.2
    · rw [update_of_ne hy]
      exact (inner_amplitude hη y).1
  · rw [amplitude_p_forward hc h.2.2.le]
    exact magnet_update_pos hβ (isInner_p hη) (hη x).2.2.1
      ⟨h.2.2, (forward_bounds h.1 h.2.1 hθ h.2.2).1⟩ y

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
