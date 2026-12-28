module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Return.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Kernel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Dilation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Far

/-! A fixed law supplies both physical returns, including collision
readings of all charges. The tolerance is chosen once at the fixed
separated pair, before either radius or either point list. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Collision Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open NonGaussian.Harmonic.Magnetic (mesh)
open NonGaussian.Harmonic.Spatial (unit unit_pos)
open FirstZero.Return (Tail shift_up shift_down)
open FirstZero.Orbit (Snapshot change list Cycle ReturnsWith)
open Collision.Ring (factor factor_pos)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {z : UnitFn} {Δ : ℝ} {u : ℕ → ℕ} {U : Tail} {q : Cycle}

theorem returns_of_list (h : Snapshot ν S z Q U) (L : Filter ℕ) {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n)
    (hs : ∀ n, ∀ {P N : List (Point 2)}, (P ++ N).Nodup →
      list U ν z (P.map (r n • ·)) (N.map (r n • ·)) =
        (r n ^ (-Δ))^(P.length+N.length) * list U ν z P N) :
    ReturnsWith U ν z Q (factor Δ) (map r L) := by
  intro k x y hxy ε he
  obtain ⟨δ,hδ,hb⟩ := FirstZero.Orbit.readout_collision_on h k hxy ε he
  rw [← List.ofFn_const,← List.ofFn_const] at hb
  refine ⟨δ,hδ,eventually_map.mpr (Eventually.of_forall fun n P N hi hP hN => ?_)⟩
  let a (p : Point 2) := (r n)⁻¹ • p
  have hi' : ((List.ofFn P).map a ++ (List.ofFn N).map a).Nodup := by
    rw [← List.map_append]
    exact hi.map (smul_right_injective _ (inv_ne_zero (hr n).ne'))
  have hw := hb _ _ hi'
    (by rw [List.map_ofFn,Cloud.close_ofFn]; exact fun i => Cloud.unscale_near (hr n) (hP i))
    (by rw [List.map_ofFn,Cloud.close_ofFn]; exact fun i => Cloud.unscale_near (hr n) (hN i))
  have hpow : (r n ^ (-Δ))^(k+k) = factor Δ (r n)^k := by
    rw [← two_mul,pow_mul,← Real.rpow_mul_natCast (hr n).le,Nat.cast_two,
      factor,show -Δ * 2 = -2 * Δ by ring]
  have hl := hs n hi'
  simp only [List.map_map,Function.comp_def,a,smul_inv_smul₀ (hr n).ne',List.map_id',
    List.length_map,List.length_ofFn,hpow] at hl
  have hp := pow_pos (factor_pos Δ (hr n)) k
  rw [hl,← mul_sub,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left hw hp.le

theorem returns (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (mesh (u i))) Q)
    (hs : Scales Q Δ) (hU : (q.main.val : Filter ℕ) ≤ map u atTop) (c : Spacing) :
    ReturnsWith q.main ν (adjust c (probeUnit ν S f)) (change c Q) (factor Δ) (q.radial : Filter ℝ) ∧
    ReturnsWith q.main ν (adjust c (probeUnit ν S f)) (change c Q) (factor Δ) q.far := by
  have hh := snapshot hν hS hf hu hl hU c
  constructor
  · rw [Cycle.radial,Ultrafilter.coe_map]
    exact returns_of_list hh _ unit_pos fun n _ _ hi =>
      shifted_list hν hS hf hu hl hs hU c ⟨unit n,unit_pos n⟩ (shift_down n q.main)
        (FirstZero.Orbit.mesh_down q.main n) hi
  exact returns_of_list hh _ (pow_pos zero_lt_two) fun n _ _ hi =>
    shifted_list hν hS hf hu hl hs hU c ⟨(2:ℝ)^n,pow_pos zero_lt_two n⟩ (shift_up n q.main)
      (FirstZero.Orbit.mesh_up q.main n) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
