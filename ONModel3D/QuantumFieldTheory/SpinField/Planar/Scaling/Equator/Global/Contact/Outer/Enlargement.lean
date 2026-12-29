module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Buffered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Enlargement

/-! Compare every bounded pair with its strictly enlarged physical
windows. The true lattice observations use the sampled rotations
and displacements at every scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter MeasureTheory Critical StatisticalMechanics UniqueCFT.Entropy
open Plane.Bridge (Config)
open Recovery.Plane (Realization)
open Loop.Time
open Loop.Time.Light.Plane (localNet origin)
open Recovery.Strong.Mesh (field)
open Recovery.Plane.Contact (collarRegion collarInner collarOuter exceptional)
open NonGaussian (betaChi)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ht : Tendsto t atTop atTop) (ha' : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

/-- Weak exterior localization with a positive margin at the chosen
regular parameter, only for the six actual regions. -/
def CollarLimit : Prop :=
  ∀ (A B : Finset ℂ) (u v s : ℝ), 0 < u → 0 < v → s ∈ Set.Ioo (0:ℝ) 1 →
    Disjoint (closure (collarOuter A u s)) (closure (collarOuter B v s)) →
    (∀ i, s ∉ exceptional μ (collarRegion A B u v i)) →
    ∀ i w, s < w → ∃ p ∈ Set.Ioo s w,
      BufferedLimit r (collarRegion A B u v i p) (collarRegion A B u v i w)

include r hν hS ha hlim hμ ht ha' in
theorem enlargement (hU : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter Light.Index) ≤ Light.mesh U)
    (hlo : ∀ D, IsOpen D → InnerReach r D) (hhi : CollarLimit r)
    (hprod : SeparatedProducts hν hV (ht.mono_left hU))
    (hr : Sweep.PlanarRigid (origin hν hV (ht.mono_left hU)) (localNet hν hV (ht.mono_left hU))) :
    Lower.Enlargement (origin hν hV (ht.mono_left hU)) (localNet hν hV (ht.mono_left hU)) t V := by
  intro ω hω F G X Y hF hG hx hX hy hY hFX hGY hXY
  obtain ⟨θ,hθ⟩ := Lower.Rectangle.pose_limit ω U
  obtain ⟨A,B,u,v,s,hu,hv,hs,hreg,hFA,hGB,hAP,hBQ,hPX,hQY,hd,hA,hB,hP,hQ,hpo,hqo⟩ :=
    rotated_collar μ θ hF hG hx hy hFX hGY hXY
  have hd' : Disjoint (closure (collarOuter A u s)) (closure (collarOuter B v s)) := by
    refine Set.disjoint_left.mpr fun x h₁ h₂ => ?_
    exact Set.disjoint_left.mp hd
      (mem_closure_image (rotation θ).continuous.continuousAt h₁)
      (mem_closure_image (rotation θ).continuous.continuousAt h₂)
  have hcomp := buffered_comparison (θ := θ) r hν hS ha hlim hμ ht ha' hω hu hv hreg hlo
    (hhi A B u v s hu hv hs hd' hreg) hX hY hx hy (hXY.mono subset_closure subset_closure)
    hA hB hP hQ hpo hqo hAP hBQ hPX hQY
  have hp := hprod.products hr hω hθ hP hQ hX hY hx hy hPX hQY hXY
  exact window hν hU hV hθ (subset_closure.trans hFA) (subset_closure.trans hGB)
    (subset_closure.trans hAP) (subset_closure.trans hBQ) (hd.mono subset_closure subset_closure)
    hA.bounded hB.bounded hp hcomp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
