module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law.Read

/-! Pair two formal tests at a lattice displacement, using the
normalized law on the original letters. One block step introduces
exactly the previously controlled splitting error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Restart.Layer (shiftMap)
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates packet_stationary_read)
open Letter.Center (reading)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Module MvPowerSeries Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d e : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Setup v r)

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "S" => shiftMap v.fixed v.homogeneous

def raw (u : Site) : Test →ₗ[R] Test →ₗ[R] R where
  toFun F := (reading s.dynamics.Q).comp ((multiplySeries F).comp (linear (S u)))
  map_add' F G := by
    apply LinearMap.ext
    intro H
    simp only [LinearMap.comp_apply,LinearMap.add_apply,multiplySeries_apply]
    rw [blend_comm,← multiplySeries_apply,map_add,map_add,
      multiplySeries_apply,multiplySeries_apply,blend_comm _ F,blend_comm _ G]
  map_smul' c F := by
    apply LinearMap.ext
    intro H
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,multiplySeries_apply,RingHom.id_apply]
    rw [blend_comm,← multiplySeries_apply,map_smul,map_smul,multiplySeries_apply,blend_comm _ F]

theorem raw_apply (u : Site) (F G : Test) :
    raw s u F G = reading s.dynamics.Q (blend F (linear (S u) G)) := rfl

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
  (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

theorem block_step (u : Site) (F G : Test) :
    a.eval M (raw s (width m • u) F G) -
      a.eval M (reading s.dynamics.Q (splitError s F G (width m • u))) =
    a.eval M (raw s u (posterior s F) (posterior s G)) := by
  rw [raw_apply,packet_stationary_read s a,splitError,map_sub,map_sub,
    sub_sub_cancel,raw_apply,posterior,posterior_translate_series]

theorem scaled_step (u : Site) (F G : Test) (d e : ℝ) :
    ((width m:ℝ)^(d+e)) • (a.eval M (raw s (width m • u) F G) -
      a.eval M (reading s.dynamics.Q (splitError s F G (width m • u)))) =
    a.eval M (raw s u (rescale s d F) (rescale s e G)) := by
  rw [block_step,rescale,rescale,LinearMap.smul_apply,LinearMap.smul_apply,
    map_smul (raw s u),LinearMap.smul_apply,map_smul (raw s u (posterior s F)),
    smul_eq_mul,smul_eq_mul,← mul_assoc,← map_mul,← Real.rpow_add (zero_lt_two.trans v.wide),
    map_mul,c_eq_algebraMap,AlgHom.commutes]
  exact Algebra.smul_def ((width m:ℝ)^(d+e))
    (a.eval M (raw s u (posterior s F) (posterior s G)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
