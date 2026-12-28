module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Side

/-! Average a measurable gap over the two simultaneous pulses.
No joint measurability of the conditional information is needed. -/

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

theorem Test.fiber (h : Test n c L v C tag) (hJ : J ∈ Block.pinsets v) (hL : 1 ≤ L)
    (hm : 1 ≤ m) (hd : δ ∈ Set.Ioc (0:ℝ) 1) (hM : 3 ≤ M) (hl : 1 / M ≤ δ)
    (hs : Offered ν n M (margin n) m (width L) E)
    {g : (Near × I → ℝ) → ℝ≥0∞} (hg : Measurable g)
    (hp : ∀ a, g a ≤ 2 * (E + Block.Band.info ν c L v J false (table C tag m a false) +
      Block.Band.info ν c L v J true (table C tag m a true)))
    {a : Near × I → ℝ} (ha : a ∈ base (Near × I) δ) :
    (∫⁻ q in cube (Fin (n+n)), g (a + shift c L v C tag δ q)) ≤ 2 * (E + E + E) := by
  have he := h.side_le hJ hL hm hd hM hl hs ha
  refine Block.append_estimate
    (hg.comp (measurable_const.add (measurable_shift c L v C tag δ)))
    (he false) (he true) ?_
  intro u _ t _
  simpa only [Function.comp_apply,Pi.add_apply,h.info,half_left,half_right] using
    hp (a + shift c L v C tag δ (Fin.append u t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height
end
