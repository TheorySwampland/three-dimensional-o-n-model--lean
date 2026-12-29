module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Net

/-! All compact readings in a bounded region belong to the algebra of
one closed coordinate rectangle. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Protect

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (compactNet localNet rectangle mem_rectangle compactNet_le observe_mem)

theorem enclose {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop) {D : Set ℂ} (hd : Bornology.IsBounded D) :
    ∃ a b : ℂ, compactNet hν hv ht D ≤ localNet hν hv ht (rectangle a b) := by
  obtain ⟨R,hR⟩ := hd.exists_norm_le
  let a : ℂ := ⟨-R,-R⟩
  let b : ℂ := ⟨R,R⟩
  have hbox : D ⊆ rectangle a b := by
    intro x hx
    have hre := abs_le.mp ((Complex.abs_re_le_norm x).trans (hR x hx))
    have him := abs_le.mp ((Complex.abs_im_le_norm x).trans (hR x hx))
    exact mem_rectangle.mpr ⟨⟨hre.1,him.1⟩,⟨hre.2,him.2⟩⟩
  refine ⟨a,b,(compactNet_le hν hv ht).mpr ?_⟩
  intro P X hP hX
  obtain ⟨_,_,hKD,hK⟩ := hP
  exact observe_mem hν hv ht ⟨a,b,Set.Subset.rfl,hK.mono fun _ hi x hx => hbox (hKD (hi x hx))⟩ hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Protect
end
