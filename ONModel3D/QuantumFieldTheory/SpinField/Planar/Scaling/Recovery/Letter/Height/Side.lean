module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Compare

/-! Both sides use the same original finite conditional law, the
same pinned sites and the same initial vector of cell heights. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open Letter.Window (Near)
open scoped ENNReal

open Mesh.Height.Minimum (cube mem_cube measurable_cube volume_cube)
open Block.Band (main mid unit start stop margin)
open Block (center width)
open Classical

variable {I : Type} [Fintype I]
    {n L : ℕ} {c v : Site} {C : Near × I → Finset Site} {tag : Near × I → Bool}
    {m δ : ℝ}
    {ν : Mesh.Grid.Law} {M : ℝ} {J : Finset Site} {E : ℝ≥0∞}

open Block.Band (info Offered)
open StatisticalMechanics.PhaseDiagram

theorem Test.side_le (h : Test n c L v C tag) (hJ : J ∈ Block.pinsets v) (hL : 1 ≤ L)
    (hm : 1 ≤ m) (hd : δ ∈ Set.Ioc (0:ℝ) 1) (hM : 3 ≤ M) (hl : 1 / M ≤ δ)
    (hs : Offered ν n M (margin n) m (width L) E) {a : Near × I → ℝ}
    (ha : a ∈ base (Near × I) δ) (b : Bool) :
    (∫⁻ u in cube (Fin n), info ν c L v J b (family c L v C tag m δ a b u)) ≤ E := by
  have ht := h.motion b (zero_le_one.trans hm) hd hM hl ha
  have hpow : m ≤ m ^ 3 := le_self_pow₀ hm (by decide)
  have hw := hs (center c L v) (exterior 0) (unit b) (Block.Band.unit_eq b)
    m le_rfl hpow _ _ _ _ (Block.Band.source_subset c L v b)
    (Block.Band.sink_disjoint c v hL b) (Block.Band.sink_subset c L v b)
    (Block.Band.pins_subset c L hJ) (Block.pinsets_rect c L hJ)
    (h.subset b) _ _ _ _ (Block.Band.layout n) ht
  simp only [info,Block.Band.law_eq]
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height
end
