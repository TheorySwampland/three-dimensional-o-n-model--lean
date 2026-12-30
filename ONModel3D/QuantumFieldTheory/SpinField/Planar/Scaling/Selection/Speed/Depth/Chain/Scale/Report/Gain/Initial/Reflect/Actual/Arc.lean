module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All intermediate integer widths between successive accepted mesh levels visit the same neighbourhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Actual

open Filter MeasureTheory Critical NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Selection.Network.Eliminate (sampleMesh sampleMesh_val)
open Selection.Network.Eliminate.Origin (Middle)
open Selection.Network.Height (Hidden)
open Selection.Letter.Packet.Field.Radial (System)
open Real (log exp)
open scoped Topology Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ C D b W q d : ℝ} {m L a k : ℕ} {R : Spacing} {U : Set (FieldLaw 2)}

local notation "t₀" => log (width L)
local notation "u₀" => log (width m)

def cell (m L a : ℕ) := width (Chain.radius m L a)

theorem cell_pos (m L a : ℕ) : 0 < cell m L a := width_pos _

theorem cell_next (m L a : ℕ) : cell m L (a+1) = cell m L a*width m := by
  rw [cell,Chain.radius,Recovery.Layer.Band.Tree.width_combine]
  rfl

private theorem arc_eq (R : Spacing) (a i : ℕ) (hi : 0 < i) :
    spacing (Speed.time t₀ u₀ a + (log i - log (cell m L a) - log R.val)) = sampleMesh R i := by
  have hh : exp (-(Speed.time t₀ u₀ a)) = (cell m L a:ℝ)⁻¹ :=
    congrArg Subtype.val (physical m L a)
  have hz : (0:ℝ) < cell m L a := Nat.cast_pos.mpr (cell_pos m L a)
  have hi' : (0:ℝ) < i := Nat.cast_pos.mpr hi
  apply Subtype.ext
  change exp (-(Speed.time t₀ u₀ a + (log i - log (cell m L a) - log R.val))) = _
  rw [neg_add_rev,show -(log i - log (cell m L a) - log R.val) =
    log R.val + log (cell m L a) - log i by ring,Real.exp_add,Real.exp_sub,
    Real.exp_add,Real.exp_log R.property,Real.exp_log hz,Real.exp_log hi',hh,sampleMesh_val R hi]
  field_simp

theorem arc (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ) (hm : 1 ≤ m) (hU : U ∈ 𝓝 Q)
    (R : Spacing) (L : ℕ) :
    ∀ᶠ a in axis ν S p Q m L, ∀ i : ℕ, cell m L a ≤ i → i ≤ cell m L (a+1) →
      law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U := by
  have := Carrier.Spin.Signal.axis_countable (Q := Q) (L := L) hν hS hp hm
  by_contra hn
  obtain ⟨j,hj,hb⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  push Not at hb
  choose i hi hi' he using hb
  let A := fun n => log (i n) - log (cell m L (j n)) - log R.val
  have hmem : ∀ᶠ n in atTop, A n ∈ Set.Icc (-log R.val) (u₀-log R.val) := by
    refine .of_forall fun n => ?_
    have hv : (0:ℝ) < cell m L (j n) := Nat.cast_pos.mpr (cell_pos m L (j n))
    have hl := Real.log_le_log hv (Nat.cast_le.mpr (hi n))
    have hu := Real.log_le_log (hv.trans_le (Nat.cast_le.mpr (hi n))) (Nat.cast_le.mpr (hi' n))
    rw [cell_next,Nat.cast_mul,Real.log_mul hv.ne' (Nat.cast_pos.mpr (width_pos m)).ne'] at hu
    unfold A
    exact ⟨by linarith only [hl],by linarith only [hu]⟩
  obtain ⟨v,_,l,hl,ht⟩ := isCompact_Icc.tendsto_subseq' hmem.frequently
  obtain ⟨hj₁,hj₂⟩ := tendsto_inf.mp (hj.comp hl.tendsto_atTop)
  have ht' := (tendsto_time (log (width L)) (log_width hm)).comp hj₁
  have hY := tendsto_comap_iff.mp hj₂
  have hu := Equator.Orbit.tendsto_timeAct hν hS hp ht' hY ht
  rw [show Equator.Orbit.timeAct p v Q = Q from
    Equator.Orbit.act_eq_of_scales hν hS hp hQ (Meet.Restart.scales s.covariance) _] at hu
  obtain ⟨n,hv⟩ := (hu.eventually_mem hU).exists
  change law ν S (probeUnit ν S p) (spacing (Speed.time (log (width L)) u₀ (j (l n)) +
    (log (i (l n)) - log (cell m L (j (l n))) - log R.val))) ∈ U at hv
  rw [arc_eq R _ _ ((cell_pos _ _ _).trans_le (hi _))] at hv
  exact he _ hv

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
