module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Pose.Buffered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Pose.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Comparison

/-! Every pair of thermal windows passes its upper tests on strictly larger
physical windows, uniformly in the sampled orientations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge

open Critical Filter MeasureTheory UniqueCFT.Entropy
open Equator.Loop.Time
open Light.Plane (nested nested_le)
open Equator.Contact.Outer (rotated_collar)
open Equator.Plane.Bridge (Config)
open Planar.Recovery.Plane.Contact (collarOuter)
open Surface.Plane (realize origin localNet SeparatedProducts)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z a : ℕ → Spacing}
    {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Surface.Realization ρ β μ π g (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu₀ : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu₀

include r hS hβ he in
theorem enlargement_of_expands (hi : Opening.Expands r)
    (hp : SeparatedProducts t (realize β v₀ τ))
    (hr : Sweep.PlanarRigid (origin β v₀ τ) (localNet β v₀ τ)) :
    Surface.Enlargement β (origin β v₀ τ) (localNet β v₀ τ) t (nested U W) := by
  intro ω hω F G X Y hF hG hx hX hy hY hFX hGY hXY
  obtain ⟨θ,hθ⟩ := Lower.Rectangle.pose_limit ω U
  obtain ⟨A,B,u,v,s,hu,hv,hs,hreg,hFA,hGB,hAP,hBQ,hPX,hQY,hd,hA,hB,hP,hQ,hpo,hqo⟩ :=
    rotated_collar μ θ hF hG hx hy hFX hGY hXY
  have hcomp := buffered_comparison (θ := θ) r hS hβ ht he hω hi hu hv hreg
    hX hY hx hy (hXY.mono subset_closure subset_closure)
    hA hB hP hQ hpo hqo hAP hBQ hPX hQY
  have hp' := products hp hr hω hθ hP hQ hX hY hx hy hPX hQY hXY
  exact window β hu₀ v₀ hθ (subset_closure.trans hFA) (subset_closure.trans hGB)
    (subset_closure.trans hAP) (subset_closure.trans hBQ) (hd.mono subset_closure subset_closure)
    hA.bounded hB.bounded hp' hcomp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge
end
