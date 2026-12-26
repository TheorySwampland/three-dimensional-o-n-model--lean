module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Dilation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Joint

/-! The actual axial covariance fixes the dilation coefficient at
every return to the family. The equality holds for each such return,
without a limiting power law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

open Filter Scaling NonGaussian QFTInfra.Foundation
open Scaling.FirstZero.Orbit (Cycle reading Snapshot list unitReading ReturnsWith
  joint_collision_on joint_of_nodup_on list_scale_up_on list_scale_down_on returns_map_on)
open Scaling.FirstZero.Return (Tail)
open Scaling.Collision (UnitFn)
open Scaling.Collision.Pole (tip tip_ne_zero)
open Harmonic.Spatial (unit unit_pos)
open scoped Topology

def radial (μ : FieldLaw 2) (r : ℝ) := reading μ 1 0 (r • tip)

variable {ν : History.State} {S : LatticeFamily} {z : UnitFn} {E : Set ℕ}
    {F : Tail → FieldLaw 2} {q : Cycle} {U V : Tail} {μ : FieldLaw 2}

theorem list_pair (h : Snapshot ν S z μ U) {x y : Point 2} (hxy : x ≠ y) :
    list U ν z [x] [y] = reading μ 1 x y := by
  have hi : ([x] ++ [y]).Nodup := by simp [hxy]
  rw [← joint_of_nodup_on h hi]
  exact joint_collision_on h 1 hxy

private theorem scale_pair (h : ∀ U, Snapshot ν S z (F U) U)
    {r c : ℝ} (hr : 0 < r) (hv : unitReading (F V) 1 = 1)
    (he : ∀ {P N : List (Point 2)}, (P ++ N).Nodup →
      list U ν z (P.map (r • ·)) (N.map (r • ·)) =
        c^(P.length+N.length) * list V ν z P N) :
    c^2 = radial (F U) r := by
  have hi : ([(0 : Point 2)] ++ [tip]).Nodup := by simp [tip_ne_zero.symm]
  have hr' : (0 : Point 2) ≠ r • tip := (smul_ne_zero hr.ne' tip_ne_zero).symm
  have ht := he hi
  simp only [List.map_cons,List.map_nil,smul_zero,List.length_cons,List.length_nil,
    list_pair (h U) hr',list_pair (h V) tip_ne_zero.symm] at ht
  change radial (F U) r = c^2 * unitReading (F V) 1 at ht
  rwa [hv,mul_one,eq_comm] at ht

theorem Orbit.inner (ho : Orbit E F q) (hz : Calibrated ν z E)
    (h : ∀ U, Snapshot ν S z (F U) U) :
    ReturnsWith q.main ν z (F q.main) (radial (F q.main)) (q.radial : Filter ℝ) := by
  obtain ⟨W,ht,hw⟩ := ho.laws.inward
  choose c hc hc' using hz.down q.main
  rw [Cycle.radial, Ultrafilter.coe_map]
  refine returns_map_on (c := c) h ht hw
    (fun k x y hxy => (ho.moments k x y hxy).inward) unit_pos ?_
    (Eventually.of_forall fun n _ _ hi => list_scale_down_on (h q.main) n (hc n) (hc' n) hi)
  filter_upwards [ho.visits.inward] with n hn
  exact ⟨hc n,scale_pair h (unit_pos n) (one hz (h _) hn)
    (fun hi => list_scale_down_on (h q.main) n (hc n) (hc' n) hi)⟩

theorem Orbit.outer (ho : Orbit E F q) (hz : Calibrated ν z E)
    (h : ∀ U, Snapshot ν S z (F U) U) :
    ReturnsWith q.main ν z (F q.main) (radial (F q.main)) q.far := by
  obtain ⟨W,ht,hw⟩ := ho.laws.outward
  choose c hc hc' using hz.up q.main
  refine returns_map_on (c := c) (r := fun n => (2:ℝ)^n) h ht hw
    (fun k x y hxy => (ho.moments k x y hxy).outward) (pow_pos zero_lt_two) ?_
    (Eventually.of_forall fun n _ _ hi => list_scale_up_on (h q.main) n (hc n) (hc' n) hi)
  filter_upwards [ho.visits.outward] with n hn
  exact ⟨hc n,scale_pair h (pow_pos zero_lt_two n) (one hz (h _) hn)
    (fun hi => list_scale_up_on (h q.main) n (hc n) (hc' n) hi)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample
end
