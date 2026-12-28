module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Shift

/-! The two records extracted from one translated height vector
are exactly the two single-shell observations. -/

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

theorem Test.read (h : Test n c L v C tag) (m δ : ℝ) (a : Near × I → ℝ)
    (q : Fin (n+n) → ℝ) (b : Bool) :
    (table C tag m (a + shift c L v C tag δ q) b).read =
      (family c L v C tag m δ a b (half b q)).read := by
  unfold Ramp.Panel.read family
  refine Finset.image_congr ?_
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_targets.mp hx
  simp only [h.weight hx,Pi.add_apply,shift,hi]

theorem Test.info (h : Test n c L v C tag) (ν : Mesh.Grid.Law) (J : Finset Site)
    (m δ : ℝ) (a : Near × I → ℝ) (q : Fin (n+n) → ℝ) (b : Bool) :
    Block.Band.info ν c L v J b (table C tag m (a + shift c L v C tag δ q) b) =
      Block.Band.info ν c L v J b (family c L v C tag m δ a b (half b q)) := by
  simp only [Block.Band.info,h.read]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height
end
