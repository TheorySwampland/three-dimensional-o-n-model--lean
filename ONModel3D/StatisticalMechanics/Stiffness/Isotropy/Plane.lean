module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Kernel

/-! The component of the limit perpendicular to a coordinate plane has the
same value on that whole plane. Monotonicity in each tangential momentum
compares every point with two points of the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter
open scoped Topology

namespace IsCurrentLimit

variable {M : Momentum → Fin 3 → Fin 3 → ℝ} {ρ : ℝ} (h : IsCurrentLimit M ρ)

include h

theorem even (x y z : ℝ) : M ![-x, y, z] 0 0 = M ![x, y, z] 0 0 := by
  simpa using h.flip0 x y z 0 0

theorem even1 (x y z : ℝ) : M ![x, -y, z] 0 0 = M ![x, y, z] 0 0 := by
  simpa using h.flip1 x y z 0 0

theorem even2 (x y z : ℝ) : M ![x, y, -z] 0 0 = M ![x, y, z] 0 0 := by
  simpa using h.flip2 x y z 0 0

theorem zero1 (x z : ℝ) : M ![x, 0, z] 0 1 = 0 ∧ M ![x, 0, z] 1 2 = 0 := by
  have h₀ := h.flip1 x 0 z 0 1
  have h₂ := h.flip1 x 0 z 1 2
  simp only [neg_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h₀ h₂
  constructor <;> linarith

theorem zero2 (x y : ℝ) : M ![x, y, 0] 0 2 = 0 ∧ M ![x, y, 0] 1 2 = 0 := by
  have h₀ := h.flip2 x y 0 0 2
  have h₂ := h.flip2 x y 0 1 2
  simp only [neg_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h₀ h₂
  constructor <;> linarith

theorem swap_normal (x y z : ℝ) : M ![x, y, z] 0 0 = M ![x, z, y] 0 0 := by
  have := h.swap12 x y z 0 0
  rwa [show Equiv.swap (1 : Fin 3) 2 0 = 0 from rfl] at this

private theorem normal_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : M ![0, p, q] 0 0 = ρ := by
  wlog hpq : p ≤ q generalizing p q
  · rw [h.swap_normal]
    exact this hq hp (le_of_not_ge hpq)
  apply le_antisymm
  · exact (h.tangent q hq.ne' hp hq hpq).trans_eq (h.level q hq)
  · rw [h.swap_normal]
    exact (h.level p hp).ge.trans (h.tangent p hp.ne' hp hq hpq)

private theorem normal_abs (p q : ℝ) : M ![0, p, q] 0 0 = M ![0, |p|, |q|] 0 0 := by
  rcases abs_choice p with hp | hp <;> rcases abs_choice q with hq | hq <;>
    simp only [hp, hq, h.even1, h.even2]

private theorem normal_single {p : ℝ} (hp : p ≠ 0) : M ![0, p, 0] 0 0 = ρ := by
  have hk : (![0, p, 0] : Momentum) ≠ 0 := fun he => hp (congrFun he 1)
  have ht := (h.tendsto_near hk ![0, 0, 1] 0 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he : (![0, p, 0] : Momentum) + s • ![0, 0, 1] = ![0, p, s] := by
    funext i
    fin_cases i <;> simp
  rw [he, h.normal_abs]
  exact (h.normal_pos (abs_pos.mpr hp) (abs_pos.mpr hs)).symm

/-- The normal component is the same constant on the whole coordinate plane. -/
theorem normal {p q : ℝ} (hn : p ≠ 0 ∨ q ≠ 0) : M ![0, p, q] 0 0 = ρ := by
  by_cases hp : p = 0
  · subst p
    rw [h.swap_normal]
    exact h.normal_single (hn.resolve_left (not_not.mpr rfl))
  by_cases hq : q = 0
  · subst q
    exact h.normal_single hp
  rw [h.normal_abs]
  exact h.normal_pos (abs_pos.mpr hp) (abs_pos.mpr hq)

theorem normal1 {x z : ℝ} (hn : x ≠ 0 ∨ z ≠ 0) : M ![x, 0, z] 1 1 = ρ := by
  have := h.swap01 x 0 z 0 0
  rw [Equiv.swap_apply_left] at this
  rw [this, h.normal hn]

theorem normal2 {x y : ℝ} (hn : x ≠ 0 ∨ y ≠ 0) : M ![x, y, 0] 2 2 = ρ := by
  have := h.swap02 x y 0 0 0
  rw [Equiv.swap_apply_left] at this
  rw [this, h.normal hn.symm]

end IsCurrentLimit

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
