module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tagged

/-! Choose one strict support margin for the continuous initial
tests and the sampled channel. This choice precedes the templates,
the graph widths and the parent lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary

open Critical MeasureTheory
open Recovery.Letter
open Letter.Period.Magnetic (Expansion Trigonometric)
open Letter.Period.Magnetic.Initial (Supported tests test_support)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Chain.Lookup (channel)

variable {A J : Type} [Fintype A] [Fintype J] {l r : ℕ}
    {f : Piece.Row l r → RealTest} {ψ : RealTest} {g : J → RealTest}
    {D : (Tag.Slot (Piece.Row l r) J → ℝ) → Law (A × Tag.Bits)}

structure Support (ψ : RealTest) (f : Piece.Row l r → RealTest) (g : J → RealTest)
    (D : (Tag.Slot (Piece.Row l r) J → ℝ) → Law (A × Tag.Bits)) where
  inner : ℝ
  inner_mem : inner ∈ Set.Ioo (0:ℝ) (1/2)
  inside : ∀ t i, Supported inner (tests t ψ f i)
  outer : ℝ
  outer_mem : outer ∈ Set.Ioo (0:ℝ) (1/2)
  cost : ℝ
  positive : 0 < cost
  expansion : ∀ (m : ℕ) (Δ : ℝ), Expansion (channel ψ f g m ((width m:ℝ)^Δ) D)
    Tag.mark Δ cost outer

theorem support [MeasurableSpace A] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {ε d : ℝ} {T : Tag.Vector (Piece.Row l r) → Law A} {e : Tag.Gain}
    (h : Tag.Fits ν ε f T e d) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (hg : ∀ j x, 3/8 < ‖x‖ → g j x = 0) (hD : Trigonometric D) :
    Nonempty (Support ψ f g D) := by
  obtain ⟨q,hq,hf⟩ := test_support h hψ
  obtain ⟨t,ht,hs⟩ := Chain.Lookup.support h hψ hg
  obtain ⟨C,hC,he⟩ := Chain.Lookup.expansion hD hs
  exact ⟨⟨q,hq,hf,t,ht,C,hC,he⟩⟩

omit [Fintype J] in
theorem Support.margin (p : Support ψ f g D) :
    ∃ u ∈ Set.Ioo (1/3:ℝ) (1/2), p.inner < u ∧ p.outer < u := by
  obtain ⟨u,hu,hv⟩ := exists_between (max_lt (show (1/3:ℝ) < 1/2 by norm_num)
    (max_lt p.inner_mem.2 p.outer_mem.2))
  exact ⟨u,⟨(max_lt_iff.mp hu).1,hv⟩,max_lt_iff.mp (max_lt_iff.mp hu).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary
end
