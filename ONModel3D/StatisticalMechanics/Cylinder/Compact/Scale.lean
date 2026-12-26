module

public import ONModel3D.StatisticalMechanics.Cylinder.Compact.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Derivative
public import ONModel3D.StatisticalMechanics.Cylinder.Frame.Action

/-! Rescale the finite-width representative to the unit chart.
The derivative at the pole can then be tested on varying directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compact

open Filter
open Direction (column north)
open Restriction (H)
open scoped Topology

variable {N : ℕ+} {r : ℕ} {β ρ : ℝ}

variable {α : Type*} {l : Filter α} {L : α → ℕ+} {a : α → Rotor.Field N}
  {x : Rotor.Field N} {h : α → H N} {g : H N}

theorem turn_scale (L : ℕ+) (x : Rotor.Field N) :
    Rotor.turn 1 (Chart.scale L x) = Rotor.turn L x := by
  simp [Rotor.turn, Chart.scale, div_eq_mul_inv, mul_comm]

theorem scale_limit (hL : Tendsto L l Shape.widths) (ha : Tendsto a l (𝓝 x)) :
    Tendsto (fun n => Chart.scale (L n) (a n)) l (𝓝 0) := by
  have hw : Tendsto (fun n => (L n).val) l atTop :=
    tendsto_PNat_val_atTop_atTop.comp (hL.mono_right Shape.widths_le)
  have hu : Tendsto (fun n => Real.sqrt (L n).val) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hw)
  simpa only [Chart.scale, zero_smul, Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp hu).smul ha

theorem turn_limit (hL : Tendsto L l Shape.widths) (ha : Tendsto a l (𝓝 x)) :
    Tendsto (fun n => Rotor.turn (L n) (a n)) l (𝓝 1) := by
  simpa only [Function.comp_def, turn_scale, Local.turn_zero] using
    ((Rotor.continuous_turn N 1).tendsto 0).comp (scale_limit hL ha)

theorem rotation (hL : Tendsto L l Shape.widths) (ha : Tendsto a l (𝓝 x))
    (hh : Tendsto h l (𝓝 g)) :
    Tendsto (fun n => Rotor.turn (L n) (a n) * (h n).val) l (𝓝 g.val) := by
  simpa only [one_mul, Function.comp_apply] using
    (turn_limit hL ha).mul ((continuous_subtypeVal.tendsto g).comp hh)

theorem column_eq (L : ℕ+) (x : Rotor.Field N) (g : H N) :
    column (Rotor.turn L x * g.val) = Chart.point L x := by
  rw [Frame.column_mul, (Direction.stabilizer _).mp g.property, Frame.act_north]
  rfl

theorem first_order {f : Rotor.Field N → ℝ} {F : Rotor.Field N →L[ℝ] ℝ}
    (hf : HasFDerivAt f F 0) (hL : Tendsto L l Shape.widths) (ha : Tendsto a l (𝓝 x)) :
    Tendsto (fun n => Real.sqrt (L n).val • (f (Chart.scale (L n) (a n)) - f 0))
      l (𝓝 (F x)) := by
  have hu : Tendsto (fun n => Real.sqrt (L n).val • Chart.scale (L n) (a n)) l (𝓝 x) := by
    simpa only [Chart.scale, smul_inv_smul₀ (Chart.sqrt_pos _).ne'] using ha
  simpa only [zero_add] using (hasFDerivWithinAt_univ.mpr hf).lim (scale_limit hL ha)
    (Eventually.of_forall fun _ => Set.mem_univ _) hu

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compact
end
