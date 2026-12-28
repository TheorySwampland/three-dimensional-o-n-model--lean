module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Average

/-! An estimate for the mean gap with independent heights on the
original near cells. The number of cells does not enter the bound. -/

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

theorem Test.square (h : Test n c L v C tag) (hJ : J ∈ Block.pinsets v) (hL : 1 ≤ L)
    (hm : 1 ≤ m) (hd : δ ∈ Set.Ioc (0:ℝ) 1) (hM : 3 ≤ M) (hl : 1 / M ≤ δ)
    (hv : volume (base (Near × I) δ) ≤ 2)
    (hs : Offered ν n M (margin n) m (width L) E)
    {f : (Near → I → unitInterval) → ℝ} (hf : Gap.Report.Test f 2)
    (hp : ∀ e, ENNReal.ofReal (f e ^ 2) ≤ 2 * (E +
      Block.Band.info ν c L v J false (panel C tag m e false) +
      Block.Band.info ν c L v J true (panel C tag m e true))) :
    ENNReal.ofReal ((∫ e, f e ∂Measure.pi fun _ : Near =>
      (volume : Measure (I → unitInterval))) ^ 2) ≤ 2 * (E + E + E) * 2 := by
  obtain ⟨g,hg,hout,hin,he⟩ := uniform (hf.1.pow_const 2).ennreal_ofReal
  refine (Mesh.Height.Distance.second_mean hf).trans ?_
  rw [← he]
  refine h.integrate hd.1.le hv hg (fun _ ha => h.fiber hJ hL hm hd hM hl hs hg ?_ ha)
  intro a
  by_cases ha : a ∈ cube (Near × I)
  · rw [hin a ha]
    exact hp (fun x i => ⟨a (x,i),mem_cube.mp ha (x,i)⟩)
  · rw [hout a ha]
    exact bot_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height
end
