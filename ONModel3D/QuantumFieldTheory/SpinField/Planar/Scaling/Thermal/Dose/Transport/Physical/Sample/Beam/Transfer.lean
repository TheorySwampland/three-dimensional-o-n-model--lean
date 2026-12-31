module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Screen

/-! An observed pair of windows has the prescribed real projection
on the coupled lattice plane. This identifies its strong limit in
the physical plane frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics
open Stiffness.Markov (reindex)
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Strong.Mesh (field)
open Planar.Recovery.Plane.Embedding (translate_field shifting_eval)
open Selection.Network.Eliminate.Origin.Outside (turn turn_apply)
open Selection.Letter.Packet.Field.Annulus (move)
open Thermal.Exclusion.Wall (Observable)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Thermal.Exclusion.Detection.Positive.Cross.Phase (part part_le)
open Along (flight)
open Sample.Tilt (offset offset_limit)
open scoped Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {Z : Ξ → Field 2}
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {M : FieldLaw 2} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {s w t Δ : ℝ} (h : Realizes ν S p u M) (hS : IsRawField S)

open Equator.Rigid.Special.Axis.Dilation.Reality (square square_ae)
open Equator.Rigid.Special.Axis.Purity (carry)
open Equator.Quiet.Level.Disk (scale_keeps scaleField scaleTest)
open Equator.Quiet.Level.Disk.Path (recordStar recordStar_project)
open UniqueCFT.Entropy.Kosaki (complexVector)
open Planar.Recovery.Plane (space project face face_le)
open Planar.Recovery.Plane.Embedding (projection_real subspace lattice lattice_limit)
open Planar.Recovery.Plane.Transport (record tendsto_iff embedded project_field)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Sample.Observed (restore swapped copy re real_copy restore_carry)
open scoped ComplexConjugate

open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Positive.Disk (project0)
open Thermal.Exclusion.Detection.Positive.Cross.Plane (embed)
open Selection.Network.Eliminate.Origin.Outside (turn_prediction)
open Planar.Recovery.Plane.Embedding (insert pull)

variable (hν : IsFreeBoundaryState betaChi ν)
    (ha : Vanishing a) (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 M))
    (hn : M.toMeasure ≠ Measure.dirac (0 : Field 2))
    (r₀ : Realization ρ ν.toMeasure M π Z (fun i => field S z (a i)))

open Planar.Recovery.Separation.Transfer (Square)
open Thermal.Exclusion.Detection.Positive.Disk.Slit (recenter_time time_zero)

theorem observed (Y : Observable) :
    ⇑(restore hν (embed (project0 Y))) =ᵐ[ν.toMeasure]
      ν.toMeasure[⇑Y ∘ reindex (Selection.Network.Eliminate.Origin.Outside.turn 0) | face] := by
  have hi := turn_prediction hν 0 Y
  rw [Mixing.Purify.read,recenter_time,Nat.cast_zero,neg_zero,time_zero] at hi
  exact (Lp.coeFn_compMeasurePreserving _ (swapped hν)).trans hi.symm

include hν hS ha hl hn r₀ in
theorem transfer {Y : ℕ → Observable} {e : Bool} {g f : SpinTest 2}
    (hs : Square ρ (fun i => (⇑(Y i) ∘ reindex (Selection.Network.Eliminate.Origin.Outside.turn 0)) ∘ π i)
      (reading e g f s w ∘ Z)) :
    Tendsto (fun i => dist (embed (project0 (Y i)))
      (carry hν ((lattice r₀ (trace M e g f s w)).val i))) atTop (𝓝 0) := by
  let x := trace M e g f s w
  have hh (i : ℕ) : MemLp (⇑(Y i) ∘ reindex (Selection.Network.Eliminate.Origin.Outside.turn 0)) 2 ν.toMeasure :=
    ((Y i).continuous.comp (reindex (Selection.Network.Eliminate.Origin.Outside.turn 0)).continuous).memLp_of_hasCompactSupport
      (.of_compactSpace _)
  have hp := r₀.forecast hν hS ha hl hn (reading_mem M e g f s w) hh hs
  have ht : Tendsto (fun i => copy (r₀.mesh i) (restore hν (embed (project0 (Y i))))) atTop
      (𝓝 (copy r₀.field (re M.toMeasure x.val))) := by
    refine (tendsto_iff (fun i => embedded (r₀.mesh i) (observed hν (Y i))) ?_).mpr hp
    rw [show x = trace M e g f s w from rfl,trace_re]
    exact project_field r₀.field zeroRecord_le (reading_mem M e g f s w).coeFn_toLp
  have hv := ((re ρ).continuous.tendsto _).comp (lattice_limit r₀ hν hS ha hl hn x)
  rw [real_copy] at hv
  have hd := ht.dist hv
  rw [dist_self] at hd
  refine hd.congr fun i => ?_
  change dist _ (re ρ (Planar.Recovery.Plane.Embedding.pull (r₀.mesh i) ((lattice r₀ x).val i).val)) = _
  rw [real_copy,← restore_carry hν,(copy (r₀.mesh i)).isometry.dist_eq,(restore hν).isometry.dist_eq]

variable (r : Realization ρ ν.toMeasure M π Z (fun i => field S (probeUnit ν S p) (Window.mesh h i)))

include hν hn in
theorem screen_limit (g f : Annulus t) (s w : ℝ) (e : Bool) :
    Tendsto (fun i => dist (embed (project0 (Tilt.screen h hS g f s w e i)))
      (carry hν ((lattice r (trace M e g.val f.val s w)).val i))) atTop (𝓝 0) :=
  transfer hS hν (vanishing_reciprocal h.strict h.pos) h.limit.1 hn r
    (pair_square h hS r e g.val f.val s w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam
end
