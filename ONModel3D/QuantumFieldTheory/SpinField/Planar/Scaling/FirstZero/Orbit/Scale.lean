module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Definition
import Mathlib.Analysis.SpecificLimits.Basic

/-! The selected dyadic tail is the inner limit at both returning scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter NonGaussian.Harmonic QFTInfra.Foundation
open Cloud (Stage)
open scoped Topology

namespace Cycle

variable (q : Cycle)

def radial : Ultrafilter ℝ := q.inward.val.map Spatial.unit

def far : Filter ℝ := map (fun n : ℕ => (2 : ℝ)^n) (q.outward.val : Filter ℕ)

def phase : Filter (ℝ × Stage) := (q.radial : Filter ℝ).curry (stage q.main : Filter Stage)

def double : Filter (ℝ × ℝ × Stage) := (q.radial : Filter ℝ).curry q.phase

instance : q.far.NeBot := by unfold far; infer_instance

theorem far_le : q.far ≤ atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).mono_left q.outward.property

theorem radial_le : (q.radial : Filter ℝ) ≤ 𝓝[>] 0 := by
  rw [radial, Ultrafilter.coe_map]
  exact tendsto_nhdsWithin_iff.mpr
    ⟨Spatial.unit_zero (tendsto_id.mono_left q.inward.property), Eventually.of_forall Spatial.unit_pos⟩

theorem radial_dyadic :
    ∀ᶠ r in (q.radial : Filter ℝ), ∃ m : ℕ, r = Spatial.unit m := by
  rw [radial, Ultrafilter.coe_map, eventually_map]
  exact Eventually.of_forall fun m => ⟨m,rfl⟩

theorem radial_pos : ∀ᶠ r in (q.radial : Filter ℝ), 0 < r :=
  q.radial_le self_mem_nhdsWithin

theorem radial_zero : Tendsto id (q.radial : Filter ℝ) (𝓝 0) :=
  tendsto_id.mono_right (q.radial_le.trans nhdsWithin_le_nhds)

private def phases : Ultrafilter (ℝ × Stage) :=
  q.radial.bind fun r => (stage q.main).map (r, ·)

instance : q.phase.NeBot := Ultrafilter.neBot q.phases

instance : q.double.NeBot :=
  Ultrafilter.neBot (q.radial.bind fun r => q.phases.map (r, ·))

theorem outer_limit : Tendsto Prod.fst q.double (q.radial : Filter ℝ) :=
  tendsto_fst.mono_left curry_le_prod

theorem inner_limit : Tendsto Prod.snd q.double q.phase :=
  tendsto_snd.mono_left curry_le_prod

theorem stage_limit : Tendsto Prod.snd q.phase ((stage q.main) : Filter Stage) :=
  tendsto_snd.mono_left curry_le_prod

theorem radius_limit : Tendsto Prod.fst q.phase (q.radial : Filter ℝ) :=
  tendsto_fst.mono_left curry_le_prod

theorem phase_bounded {f : ℝ × Stage → ℝ} {A B : ℝ}
    (h : ∀ᶠ p in q.phase, A ≤ f p ∧ f p ≤ B) :
    Tendsto f q.phase (𝓝 (limUnder q.phase f)) ∧ A ≤ limUnder q.phase f ∧ limUnder q.phase f ≤ B := by
  have hm : Set.Icc A B ∈ q.phases.map f := Ultrafilter.mem_map.mpr h
  obtain ⟨x,hx,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  have hl : Tendsto f q.phase (𝓝 x) := ht
  rw [hl.limUnder_eq]
  exact ⟨hl,hx⟩

def slope (ν : State) (z : UnitFn) (Δ : ℝ) :=
  limUnder q.phase fun p => Lower.ref ν z p.2 (Lower.short Δ p.1 p.2)

end Cycle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
end
