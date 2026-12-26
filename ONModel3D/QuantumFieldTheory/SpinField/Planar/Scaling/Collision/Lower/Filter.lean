module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Definition

/-! The curried filter is itself an ultrafilter. It takes the lattice
limit at each radius before shrinking that radius, so a bounded reading
converges without selecting new subsequences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter
open Cloud (Stage cluster)
open scoped Topology

theorem radial_pos : ∀ᶠ r in (radial : Filter ℝ), 0 < r :=
  radial_le self_mem_nhdsWithin

theorem radial_zero : Tendsto id (radial : Filter ℝ) (𝓝 0) :=
  tendsto_id.mono_right (radial_le.trans nhdsWithin_le_nhds)

private noncomputable def phases : Ultrafilter (ℝ × Stage) :=
  radial.bind fun r => cluster.map (r, ·)

instance : phase.NeBot := Ultrafilter.neBot phases

instance : double.NeBot :=
  Ultrafilter.neBot (radial.bind fun r => phases.map (r, ·))

theorem outer_limit : Tendsto Prod.fst double (radial : Filter ℝ) :=
  tendsto_fst.mono_left curry_le_prod

theorem inner_limit : Tendsto Prod.snd double phase :=
  tendsto_snd.mono_left curry_le_prod

theorem stage_limit : Tendsto Prod.snd phase (cluster : Filter Stage) :=
  tendsto_snd.mono_left curry_le_prod

theorem radius_limit : Tendsto Prod.fst phase (radial : Filter ℝ) :=
  tendsto_fst.mono_left curry_le_prod

theorem phase_bounded {f : ℝ × Stage → ℝ} {A B : ℝ}
    (h : ∀ᶠ p in phase, A ≤ f p ∧ f p ≤ B) :
    Tendsto f phase (𝓝 (limUnder phase f)) ∧ A ≤ limUnder phase f ∧ limUnder phase f ≤ B := by
  have hm : Set.Icc A B ∈ phases.map f := Ultrafilter.mem_map.mpr h
  obtain ⟨x,hx,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  have hl : Tendsto f phase (𝓝 x) := ht
  rw [hl.limUnder_eq]
  exact ⟨hl,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
