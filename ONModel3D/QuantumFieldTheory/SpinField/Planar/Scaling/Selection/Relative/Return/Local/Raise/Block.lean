module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Poisson

/-! A translation discrepancy that scales by one ordinary reverse
step tends to zero along block powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise

open Critical Reference Meet.Reading Stress Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet Letter.Packet.Field
open Letter.Period.Local.Control (Bound bound_norm of_limit)
open LocalTest (regular reverse)
open Meet.Restart.Layer (shiftMap shiftMap_apply shift_unit)
open Letter.Center.Test (orbit orbit_zero orbit_succ orbit_reverse summable_size)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {L : Module.Dual ℝ (regular v.fixed)}

def discrepancy (L : Module.Dual ℝ (regular v.fixed)) (u : Site) :=
  L.comp (shiftMap v.fixed v.homogeneous u - 1)

theorem discrepancy_apply (L : Module.Dual ℝ (regular v.fixed)) (u : Site)
    (x : regular v.fixed) :
    discrepancy (v := v) L u x = L (shiftMap v.fixed v.homogeneous u x) - L x :=
  map_sub L _ _

theorem controlled (hL : Controlled L) (u : Site) :
    Controlled (discrepancy (v := v) L u) := by
  let S := Meet.Restart.Layer.translate v.homogeneous u
  let T := shiftMap v.fixed v.homogeneous u - 1
  have ht : Bound (fun y : regular v.fixed => ‖(T y).val‖) := by
    refine ((bound_norm.smul (norm_nonneg S)).add bound_norm).mono fun y => ?_
    exact (norm_sub_le (S y.val) y.val).trans (add_le_add_left (S.le_opNorm _) _)
  obtain ⟨k,p,hp,C,hC,h⟩ := hL
  have hb := of_limit (U := fun _ => T) (T := T) (fun _ => ht)
    (fun _ => tendsto_const_nhds) k p hp
  exact (hb.smul hC).mono (fun x => h (T x))

theorem block_limit (hL : Controlled L)
    (step : ∀ u x, discrepancy (v := v) L (width m • u) x =
      discrepancy (v := v) L u (reverse v.estimates x))
    (u : Site) (x : regular v.fixed) :
    Tendsto (fun t : ℕ => L (shiftMap v.fixed v.homogeneous ((width m)^t • u) x))
      atTop (𝓝 (L x)) := by
  have he (t : ℕ) : discrepancy (v := v) L ((width m)^t • u) x =
      discrepancy (v := v) L u (orbit v.estimates x t) := by
    induction t generalizing x with
    | zero =>
      rw [pow_zero,one_smul,orbit_zero,map_sub,map_smul,
        discrepancy_apply L u (Meet.Restart.Layer.unitTest v.estimates),
        shift_unit,sub_self,smul_zero,sub_zero]
    | succ t ih =>
      rw [pow_succ',mul_smul,step,ih,orbit_reverse]
  obtain ⟨k,p,hp,C,hC,h⟩ := controlled (v := v) hL u
  have hs := ((summable_size v.estimates x k p hp).mul_left C).tendsto_atTop_zero
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hs
  rw [← discrepancy_apply (v := v),he]
  exact h _

theorem restore (hL : Controlled L)
    (step : ∀ u x, discrepancy (v := v) L (width m • u) x =
      discrepancy (v := v) L u (reverse v.estimates x))
    {u : Site} (hk : Kills v u L) (x : regular v.fixed) :
    L (shiftMap v.fixed v.homogeneous u x) = L x :=
  hk.invariant (controlled (v := v) hL u) (block_limit hL step u) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise
end
