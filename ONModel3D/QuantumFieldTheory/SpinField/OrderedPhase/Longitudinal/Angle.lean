module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Two special tilts in the short longitudinal argument. Symbols such
as x₂y represent the long-wave vectors of the indicated monomials.
All operations on these vectors are real linear combinations. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

variable {N c d : ℝ}

private theorem angle_sqrt (hN : 0 ≤ N) {k : ℝ} (hk : 0 < k)
    (hc : c = Real.sqrt (k / (N + 1 + k)))
    (hd : d = Real.sqrt ((N + 1) / (N + 1 + k))) :
    0 < c ∧ c < 1 ∧ 0 < d ∧ d = Real.sqrt (1 - c^2) ∧
    c^2 + d^2 = 1 ∧ c^2 = k * d^2 / (N + 1) := by
  have hc' : 0 < c := hc.symm ▸ Real.sqrt_pos.mpr (by positivity)
  have hd' : 0 < d := hd.symm ▸ Real.sqrt_pos.mpr (by positivity)
  have hc₂ : c^2 = k / (N + 1 + k) := by rw [hc, Real.sq_sqrt (by positivity)]
  have hd₂ : d^2 = (N + 1) / (N + 1 + k) := by rw [hd, Real.sq_sqrt (by positivity)]
  have hu : c^2 + d^2 = 1 := by
    rw [hc₂, hd₂, ← add_div, add_comm k, div_self (by positivity)]
  refine ⟨hc', ?_, hd', ?_, hu, ?_⟩
  · nlinarith [sq_pos_of_pos hd']
  · rw [show 1 - c^2 = d^2 by linarith only [hu], Real.sqrt_sq hd'.le]
  · rw [hc₂, hd₂]
    field_simp

theorem exists_angle_two (hN : 0 ≤ N) :
    ∃ c d : ℝ, 0 < c ∧ c < 1 ∧ 0 < d ∧ d = Real.sqrt (1 - c^2) ∧
      c^2 + d^2 = 1 ∧ c^2 = d^2 / (N + 1) ∧
      c = Real.sqrt (1 / (N + 2)) ∧ d = Real.sqrt ((N + 1) / (N + 2)) := by
  obtain ⟨hc,hl,hd,he,hu,hr⟩ := angle_sqrt hN zero_lt_one rfl rfl
  rw [one_mul] at hr
  exact ⟨_,_,hc,hl,hd,he,hu,hr,by rw [show N + 1 + 1 = N + 2 by ring],
    by rw [show N + 1 + 1 = N + 2 by ring]⟩

theorem exists_angle_three (hN : 0 ≤ N) :
    ∃ c d : ℝ, 0 < c ∧ c < 1 ∧ 0 < d ∧ d = Real.sqrt (1 - c^2) ∧
      c^2 + d^2 = 1 ∧ c^2 = 3 * d^2 / (N + 1) ∧
      c = Real.sqrt (3 / (N + 4)) ∧ d = Real.sqrt ((N + 1) / (N + 4)) := by
  obtain ⟨hc,hl,hd,he,hu,hr⟩ := angle_sqrt hN (by norm_num : (0 : ℝ) < 3) rfl rfl
  exact ⟨_,_,hc,hl,hd,he,hu,hr,by rw [show N + 1 + 3 = N + 4 by ring],
    by rw [show N + 1 + 3 = N + 4 by ring]⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {A : Submodule ℝ V}

/-- At the first tilt, the coefficient of the vector for X²Z is zero. -/
theorem angle_two_Z {z x₂z zy₂ : V} (ht : c^2 = d^2 / (N + 1))
    (hz : zy₂ = (1 / (N + 1)) • (z - x₂z)) :
    c^2 • x₂z + d^2 • zy₂ = (d^2 / (N + 1)) • z := by
  rw [hz, smul_smul, show d^2 * (1 / (N + 1)) = d^2 / (N + 1) by ring, ht, smul_sub]
  abel

/-- At the second tilt, the coefficient of the vector for X³Z is zero. -/
theorem angle_three_Z {xz x₃z xzy₂ : V} (ht : c^2 = 3 * d^2 / (N + 1))
    (hz : xzy₂ = (1 / (N + 1)) • (xz - x₃z)) :
    c^3 • x₃z + (3 * c * d^2) • xzy₂ = (3 * c * d^2 / (N + 1)) • xz := by
  have hc : c^3 = 3 * c * d^2 / (N + 1) := by rw [pow_succ, ht]; ring
  rw [hz, smul_smul, show 3 * c * d^2 * (1 / (N + 1)) = 3 * c * d^2 / (N + 1) by ring,
    hc, smul_sub]
  abel

theorem angle_two_odd {y x₂y y₃ : V} (hu : c^2 + d^2 = 1) (ht : c^2 = d^2 / (N + 1))
    (hy : y₃ = (3 / (N + 1)) • (y - x₂y)) :
    (2*c*d^2 - c^3) • x₂y - (c*d^2) • y₃ =
      (2*c) • x₂y - (3*c*d^2 / (N + 1)) • y := by
  have he : 2*c*d^2 - c^3 = 2*c - 3*c*d^2 / (N + 1) := by
    rw [show 3*c*d^2 / (N + 1) = 3*c*c^2 by rw [ht]; ring]
    linear_combination 2*c * hu
  rw [hy, smul_smul, show c*d^2 * (3 / (N + 1)) = 3*c*d^2 / (N + 1) by ring,
    he, sub_smul, smul_sub]
  abel

theorem angle_three_odd {xy x₃y xy₃ : V} (hu : c^2 + d^2 = 1)
    (ht : c^2 = 3 * d^2 / (N + 1)) (hy : xy₃ = (3 / (N + 1)) • (xy - x₃y)) :
    (c^2 * (3*d^2 - c^2)) • x₃y + (d^2 * (d^2 - 3*c^2)) • xy₃ =
      (2*c^2) • x₃y + (3*d^2 * (d^2 - 3*c^2) / (N + 1)) • xy := by
  have he : c^2 * (3*d^2 - c^2) = 2*c^2 + 3*d^2 * (d^2 - 3*c^2) / (N + 1) := by
    rw [show 3*d^2 * (d^2 - 3*c^2) / (N + 1) = c^2 * (d^2 - 3*c^2) by
      rw [ht]
      ring]
    linear_combination 2*c^2 * hu
  rw [hy, smul_smul, show d^2 * (d^2 - 3*c^2) * (3 / (N + 1)) =
      3*d^2 * (d^2 - 3*c^2) / (N + 1) by ring, he, add_smul, smul_sub]
  abel

theorem mem_of_angle_two_odd {y x₂y y₃ : V} (hc : 0 < c) (hu : c^2 + d^2 = 1)
    (ht : c^2 = d^2 / (N + 1)) (hy : y₃ = (3 / (N + 1)) • (y - x₂y))
    (ha : y ∈ A) (ho : (2*c*d^2 - c^3) • x₂y - (c*d^2) • y₃ ∈ A) : x₂y ∈ A := by
  rw [angle_two_odd hu ht hy] at ho
  apply (A.smul_mem_iff (by positivity : 2*c ≠ 0)).mp
  have hh := A.add_mem ho (A.smul_mem (3*c*d^2 / (N + 1)) ha)
  rwa [sub_add_cancel] at hh

theorem mem_of_angle_three_odd {xy x₃y xy₃ : V} (hc : 0 < c) (hu : c^2 + d^2 = 1)
    (ht : c^2 = 3 * d^2 / (N + 1)) (hy : xy₃ = (3 / (N + 1)) • (xy - x₃y))
    (ha : xy ∈ A) (ho : (c^2 * (3*d^2 - c^2)) • x₃y + (d^2 * (d^2 - 3*c^2)) • xy₃ ∈ A) :
    x₃y ∈ A := by
  rw [angle_three_odd hu ht hy] at ho
  apply (A.smul_mem_iff (by positivity : 2*c^2 ≠ 0)).mp
  have hh := A.sub_mem ho (A.smul_mem (3*d^2 * (d^2 - 3*c^2) / (N + 1)) ha)
  rwa [add_sub_cancel_right] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
