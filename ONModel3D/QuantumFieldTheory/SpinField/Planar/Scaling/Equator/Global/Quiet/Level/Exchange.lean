module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Cap
import Mathlib.Tactic.Linarith

/-! Exchange of the strong source limit and the angular refinement. The
source tables need no common rate over all meshes: each fixed mesh is
exhausted by a strong source, and only the part of a table below one
fixed mesh has to be small uniformly in the source. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Filter Set MeasureTheory
open scoped Topology
open Loop (Weight Expansion latitude)

/-- Tables V T n of a family of sourced states on the mesh of index n,
compared with the vacuum table with pole J and increments K. -/
structure Table (J : ℝ → ℝ) (K : ℕ → ℕ → ℝ → ℝ) (η : ℝ × ℝ → ℝ)
    (U : ℝ → ℝ → ℝ) (V : ℝ → ℕ → ℝ) : Prop where
  /-- At a fixed source the refined table exceeds the vacuum by the three caps. -/
  excess : ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ T in atTop,
    Tendsto (fun j : ℕ => V T (2^j) - ∫ z, vacuum J K η (2^j) z) atTop
      (𝓝 ((∫ z, latitude η (U T) z) + e T))
  /-- A strong source empties each fixed dyadic mesh. -/
  strong : ∀ᶠ j : ℕ in atTop, Tendsto (fun T => V T (2^j)) atTop (𝓝 0)
  /-- Late refinements are small for all strong sources together. -/
  tail : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ T in atTop, ∀ᶠ i : ℕ in atTop,
    |V T (2^j) - V T (2^i)| ≤ ε

variable {J : ℝ → ℝ} {K : ℕ → ℕ → ℝ → ℝ} {η : ℝ × ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    {V : ℝ → ℕ → ℝ} {q f : ℝ}

/-- The vacuum table and the source expansion have opposite constants. -/
theorem Table.value (h : Table J K η U V) (hw : Weight η) (he : Expansion η U f)
    (hq : Tendsto (fun m => ∫ z, vacuum J K η m z) atTop (𝓝 (2*q))) : q = -f := by
  obtain ⟨e,hz,hx⟩ := h.excess
  let L := fun T => 2*q + ((∫ z, latitude η (U T) z) + e T)
  have hL : Tendsto L atTop (𝓝 (2*q+(2*f+0))) := ((hw.limit he).add hz).const_add _
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))
  have hV : ∀ᶠ T in atTop, Tendsto (fun j : ℕ => V T (2^j)) atTop (𝓝 (L T)) := by
    filter_upwards [hx] with T hT
    exact ((hq.comp hpow).add hT).congr fun j => add_sub_cancel _ _
  have hb (ε : ℝ) (hε : 0 < ε) : |2*q+(2*f+0)| ≤ ε := by
    obtain ⟨j,hs,ht⟩ := (h.strong.and (h.tail ε hε)).exists
    have hl := (hs.sub hL).abs
    rw [zero_sub, abs_neg] at hl
    refine le_of_tendsto hl ?_
    filter_upwards [ht,hV] with T hT hv
    exact le_of_tendsto (hv.const_sub (V T (2^j))).abs hT
  have h0 := abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε =>
    (hb ε hε).trans_eq (zero_add ε).symm) (abs_nonneg _))
  linarith only [h0]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
