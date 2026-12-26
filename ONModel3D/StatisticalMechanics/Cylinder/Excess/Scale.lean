module

public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Field
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Bound
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Window
import Mathlib.Tactic

/-! A common scaled interval for widths L and 2L. Its fourth power is sublinear. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess

open Filter MeasureTheory
open scoped Topology

variable {N L R : ℕ+} {β ρ m δ ε : ℝ}

open Shape (widths)

theorem double_width : Tendsto (fun L : ℕ+ => 2*L) widths widths := by
  refine tendsto_inf.mpr ⟨tendsto_atTop_mono (fun L => show L ≤ 2*L from
    le_mul_of_one_le_left' (by decide)) (tendsto_id.mono_right Shape.widths_le), ?_⟩
  refine tendsto_principal.mpr (Eventually.of_forall fun L => ?_)
  change Even (2*L.val)
  exact even_two_mul _

theorem upper_pos (δ : ℝ) (L : ℕ+) : 0 < upper δ L :=
  Real.rpow_pos_of_pos (Shape.width_pos _) _

theorem upper_double (hδ : 0 < δ) (L : ℕ+) : upper δ L ≤ upper δ (2*L) :=
  Real.rpow_le_rpow (Nat.cast_nonneg _) (by rw [twice_val]; linarith [Shape.width_pos L]) hδ.le

theorem upper_far (hδ : 0 < δ) : Tendsto (upper δ) widths atTop :=
  (tendsto_rpow_atTop hδ).comp Skew.width_limit

theorem lower_eq (δ : ℝ) (L : ℕ+) : lower δ L = (upper δ L)⁻¹ :=
  Real.rpow_neg (Nat.cast_nonneg _) _

theorem lower_pos (δ : ℝ) (L : ℕ+) : 0 < lower δ L :=
  Real.rpow_pos_of_pos (Shape.width_pos _) _

theorem lower_double (hδ : 0 < δ) (L : ℕ+) : lower δ (2*L) ≤ lower δ L := by
  rw [lower_eq, lower_eq]
  simpa only [one_div] using one_div_le_one_div_of_le (upper_pos _ _) (upper_double hδ L)

theorem lower_small (hδ : 0 < δ) : Tendsto (lower δ) widths (𝓝 0) :=
  ((upper_far hδ).inv_tendsto_atTop).congr fun L => (lower_eq δ L).symm

theorem fourth_small (hd : δ < 1/4) :
    Tendsto (fun L => upper δ L ^ 4 / L.val) widths (𝓝 0) := by
  have h : 0 < 1 - δ*4 := by linarith
  refine (((tendsto_rpow_atTop h).comp Skew.width_limit).inv_tendsto_atTop).congr fun L => ?_
  have hp := Shape.width_pos L
  change ((L.val:ℝ) ^ (1 - δ*4))⁻¹ = _
  rw [upper, Real.rpow_sub hp, Real.rpow_one, inv_div, ← Real.rpow_mul_natCast hp.le]
  norm_num

theorem jump_le (N L : ℕ+) (β : ℝ) (hρ : 0 < ρ) (hm : 0 < m) {a : ℝ} (ha : 0 < a) :
    |jump N L β| ≤ |gap N L β ρ m a| + 16*(ρ/m)*L.val*a := by
  obtain ⟨t, _, he⟩ := Shape.secant (fun s _ => gap_deriv N L β ρ m s) ha
  rw [gap_zero, sub_zero, abs_sub_comm] at he
  have hu := he.trans_le (mul_le_mul_of_nonneg_right (slope_bound N L β t hρ hm) ha.le)
  have hh := abs_sub_le (jump N L β) (gap N L β ρ m a) 0
  rw [sub_zero, sub_zero] at hh
  linarith only [hh, hu]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess
end
