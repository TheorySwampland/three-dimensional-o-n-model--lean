module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import Mathlib.Tactic.FieldSimp

/-! Estimate an entire box by reading the unit physical box on the
rescaled mesh. The constant is common to every radius. The threshold
for sufficiently fine spacings may depend on that radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Critical Filter NonGaussian
open Harmonic.Spatial (unit unit_pos unit_zero)
open Harmonic.Magnetic (mesh)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ}

private theorem unit_box (h : Regular ν z Δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in (atBot : Filter Spacing),
      a.val ≤ 1 ∧ a.val ^ 3 * (z a).val ^ 2 * boxSum ν (meshRadius a) ≤ B := by
  obtain ⟨B,hB,hb⟩ := h.bound
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,eventually_le_atBot (⟨1,one_pos⟩ : Spacing)] with a hx ha
  have hp := a.property
  have hn : 0 < (meshRadius a : ℝ) := Nat.cast_pos.mpr (meshRadius_pos _)
  have hu : (z a).val ^ 2 * boxSum ν (meshRadius a) ≤ B * (meshRadius a : ℝ) ^ 3 :=
    (div_le_iff₀ (pow_pos hn _)).mp (by rwa [mul_div_assoc])
  refine ⟨ha,?_⟩
  calc
    _ ≤ a.val ^ 3 * (B * (meshRadius a : ℝ) ^ 3) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hu (pow_nonneg hp.le _)
    _ = B * ((meshRadius a : ℝ) * a.val)^3 := by ring
    _ ≤ B := mul_le_of_le_one_right hB.le
      (pow_le_one₀ (mul_nonneg hn.le hp.le) (meshRadius_mul_le_one ha))

/-- The volume factor is evaluated at the original mesh. Only the
susceptibility box uses the mesh divided by the fixed radius. -/
theorem box_bound (h : Regular ν z Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ᶠ n : ℕ in atTop,
      unit n ^ 3 * spinUnit z n ^ 2 * boxSum ν (reach n r) ≤ C * r ^ 3 * factor Δ r := by
  obtain ⟨B,hB,hb⟩ := unit_box h
  refine ⟨2*B,by positivity,?_⟩
  intro r hr
  let a (n : ℕ) : Spacing := ⟨unit n / r,div_pos (unit_pos n) hr⟩
  have hav : Vanishing a := by
    simpa only [Vanishing,a,zero_div,id_eq] using (unit_zero tendsto_id).div_const r
  have ha := Ratio.tendsto_atBot_of_vanishing hav
  have he (n : ℕ) : Dilation.mesh ⟨r,hr⟩ (a n) = mesh n := by
    apply Subtype.ext
    change r * (unit n / r) = unit n
    field_simp
  have hu : Tendsto (fun n => spinUnit z n / (z (a n)).val) atTop (𝓝 (r ^ (-Δ))) :=
    ((h.ratio ⟨r,hr⟩).comp ha).congr fun n =>
      congrArg (fun u => (z u).val / (z (a n)).val) (he n)
  have hf : (r ^ (-Δ)) ^ 2 = factor Δ r := by
    rw [← Real.rpow_mul_natCast hr.le,Nat.cast_two,factor,show -Δ * 2 = -2 * Δ by ring]
  have ht := hu.pow 2
  rw [hf] at ht
  have hp : 0 < factor Δ r := Real.rpow_pos_of_pos hr _
  filter_upwards [ha.eventually hb,ht.eventually_lt_const
    (show factor Δ r < 2 * factor Δ r by linarith only [hp])] with n hn ht'
  have hrn : meshRadius (a n) = reach n r := by
    rw [meshRadius_eq_floor hn.1]
    simp only [a,inv_div,reach]
  rw [← hrn]
  calc
    _ = r^3 * (spinUnit z n / (z (a n)).val)^2 *
        ((a n).val ^ 3 * (z (a n)).val ^ 2 * boxSum ν (meshRadius (a n))) := by
      have hz : 0 < (z (a n)).val := (z (a n)).property
      rw [show (a n).val = unit n / r from rfl]
      field_simp
    _ ≤ r^3 * (2 * factor Δ r) * B := by
      refine (mul_le_mul_of_nonneg_left hn.2 (by positivity : 0 ≤
        r^3 * (spinUnit z n / (z (a n)).val)^2)).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht'.le
        (pow_nonneg hr.le _)) hB.le
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
