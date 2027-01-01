module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Single.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Single.Box
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Return.Control
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The two edge estimates and the density anchor verify every annular control condition on the one chosen tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Single

open Critical Collision Filter MeasureTheory QFTInfra.Foundation NonGaussian
open Collision.Ring (Gauge BoxBound factor factor_pos spinUnit link reach mem_box_reach_iff)
open Harmonic.Magnetic (mesh vanishing)
open Harmonic.Spatial (point unit unit_pos unit_zero)
open Thermal.Bond (price)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Letter.Packet.Field.Radial (System)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ r ε : ℝ} {u : ℕ → ℕ} {a : ℕ → Spacing} {x y : Point 2}
variable (d : System Q Δ)


open Collision.Ring (factor_antitone row_bound_at)

theorem charge_control (hS : IsRawField S) (hlo : 0 < Δ) (hhi : Δ ≤ 3/4) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (mesh (u i))) atTop (𝓝 Q)) :
    Ring.Control ν (adjust (chargeUnit d) (probeUnit ν S f)) (price Δ hu) := by
  refine ⟨hν,fun {_ _} => factor_antitone hlo,fun {_ _} => factor_antitone hlo,
    fun _ => le_rfl,fun {_} => Thermal.Bond.quarter hhi,?_,?_,?_,fun {_} => charge_edge d hhi hν hS hf hu hl,
    fun {_ _} hx {_} => charge_near d hν hS hf hu hl hx,
    row_bound_at hν (charge_box d hS hν hf hu hl) (fun {_ _} => factor_antitone hlo)⟩
  · exact tendsto_rpow_neg_nhdsGT_zero (by linarith only [hlo] : -2*Δ < 0)
  · intro t ht
    refine ⟨t,ht,le_rfl,?_⟩
    intro s hs hst
    exact (factor_antitone hlo (by positivity : 0 < s/4)
      (by linarith only [hst] : s/4 ≤ t)).trans (Thermal.Bond.quarter hhi hs)
  intro t ht
  exact Real.continuousAt_rpow_const t _ (Or.inl ht.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Single
end
