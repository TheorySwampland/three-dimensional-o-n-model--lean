module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar.Panel
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Pass from the chosen ultrafilter to a single sequence retaining
all the rational widths and tolerances. Auxiliary countably many
requirements can be preserved at the same time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar

open Filter StatisticalMechanics Critical QFTInfra.Foundation
open Equator.Window.Ramp.Channel (State)

variable {ν : State} {K : Set (Point 2)} {hK : IsCompact K}
    {a : ℕ → Spacing} {s : ℝ} {U : Ultrafilter ℕ}

theorem Stable.select (hs : Stable hK ν a U s) {l : Filter ℕ} [l.IsCountablyGenerated]
    (hl : (U : Filter ℕ) ≤ l) :
    ∃ n, Tendsto n atTop l ∧ Stable hK ν (a ∘ n) atTop s := by
  let I := {p : ℚ × ℚ // s < p.1 ∧ (0:ℝ) < p.2}
  choose t ht he using fun i : I => hs i.val.1 i.property.1 i.val.2 i.property.2
  let B (i : I) : Filter ℕ := 𝓟 {n | info hK ν i.val.1 s (a n) ≤
    info hK ν i.val.1 (t i) (a n) + i.val.2}
  let L := l ⊓ ⨅ i, B i
  have hu : (U : Filter ℕ) ≤ L :=
    le_inf hl (le_iInf fun i => le_principal_iff.mpr (he i))
  let _ : L.NeBot := neBot_of_le hu
  obtain ⟨n,hn⟩ := L.exists_seq_tendsto
  refine ⟨n,hn.mono_right inf_le_left,?_⟩
  intro v hv ε hε
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hε
  let i : I := ⟨(v,q),hv,hq⟩
  have hg : Tendsto n atTop (B i) := hn.mono_right (inf_le_right.trans (iInf_le B i))
  exact ⟨t i,ht i,(tendsto_principal.mp hg).mono fun _ h =>
    h.trans (add_le_add_right hq'.le _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
