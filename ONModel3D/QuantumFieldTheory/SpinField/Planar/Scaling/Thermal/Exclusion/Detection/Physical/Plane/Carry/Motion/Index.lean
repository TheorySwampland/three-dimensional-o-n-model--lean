module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Flux.Contour
public import Mathlib.Data.Nat.Pairing

/-! Encode the triangular part of the paired physical index by
one natural index. The maximum of the decoded coordinates tends
to infinity everywhere and equals the mesh coordinate eventually
on the actual paired ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open Wall.Separation.Patch.Analytic
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed.Gap.Report renaming Test → TestBound
open scoped Classical Topology

local notation "Spin" => SpinConfiguration 2
local notation "Idx" => ℕ × ℕ

variable {ι : Type*} {l : Filter ι} {U : Ultrafilter ℕ} {L : Ultrafilter Idx}
    {N : ι → ℕ} {W X Y : ι → Probe} {t u v ε : ℝ}

def index (n : ℕ) := max (Nat.unpair n).1 (Nat.unpair n).2

def line (L : Ultrafilter Idx) := L.map Nat.pairEquiv

theorem index_top : Tendsto index atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop (Nat.pair n n)] with m hm
  by_contra! hh
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hh
  exact ((Nat.pair_lt_pair_left _ ha).trans
    (Nat.pair_lt_pair_right _ hb)).not_ge (by rwa [Nat.pair_unpair])

theorem code : Tendsto Nat.pairEquiv (L : Filter Idx) (line L : Filter ℕ) :=
  tendsto_map

variable (hl : (L : Filter Idx) ≤ atTop.curry (U : Filter ℕ))
    (hu : (U : Filter ℕ) ≤ atTop)
include hl hu

theorem mesh_top : Tendsto Prod.snd (L : Filter Idx) atTop :=
  (tendsto_snd.mono_left (hl.trans curry_le_prod)).mono_right hu

theorem line_top : (line L : Filter ℕ) ≤ atTop := by
  rw [line,Ultrafilter.coe_map]
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [(mesh_top hl hu).eventually_ge_atTop n] with z hz
  exact hz.trans (Nat.right_le_pair z.1 z.2)

theorem same : ∀ᶠ z in (L : Filter Idx), index (Nat.pairEquiv z) = z.2 := by
  have he : ∀ᶠ z in (L : Filter Idx), z.1 ≤ z.2 :=
    (eventually_curry_iff.mpr (.of_forall fun i => (eventually_ge_atTop i).filter_mono hu)).filter_mono hl
  filter_upwards [he] with z hz
  rw [index,show Nat.unpair (Nat.pairEquiv z) = z from Nat.pairEquiv.symm_apply_apply _]
  exact max_eq_right hz

theorem recover {F : ℕ → Idx → Prop} (h : ∀ᶠ z in (L : Filter Idx), F z.2 z) :
    ∀ᶠ n in (line L : Filter ℕ), F (index n) (Nat.unpair n) := by
  rw [line,Ultrafilter.coe_map,eventually_map]
  filter_upwards [h,same hl hu] with z hz he
  rw [he,show Nat.unpair (Nat.pairEquiv z) = z from Nat.pairEquiv.symm_apply_apply _]
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis
end
