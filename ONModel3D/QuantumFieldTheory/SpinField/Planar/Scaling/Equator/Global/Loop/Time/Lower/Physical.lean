module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fitted.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fitted.Orientation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Fitted.Irreducible

/-! Build the moving source using only finite-volume localization on the actual lattice patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Filter Set Real MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open Light (Index Patch)
open Light.Ultra Light.Recover
open NonGaussian (betaChi)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Ground H} {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  {ν : ProbabilityMeasure (SpinConfiguration 2)}

def Source.of_physical [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) (K : Kinematics G) (T : Translation H)
    (hT : T.Covariant G.net.alg) (R : RailMotion G.net G.vacuum 0)
    (hm : PlanarLocal (planeNet G.net))
    (hr : PlanarRigid G.vacuum (planeNet G.net))
    (hc : Notch.Compatible (planeNet G.net) G.net)
    (ho : Notch.Outer (planeNet G.net))
    (W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer)
    (hw : W G.vacuum = vector V Light.Wave.state)
    (hl : ∀ {A : Set ℂ}, IsOpen A → Window A → ∀ P : Patch,
      (∀ᶠ p in V, P.bits p ⊆ Patch.total p) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V,
        ∀ a ∈ Contact.test t (fun _ => (1,0)) A p.1 p.2.1, ∀ b,
          ‖position (1,0) b - position (1,0) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) →
      Localized V W P (planeNet G.net A))
    (he : Enlargement G.vacuum (planeNet G.net) t V) : Source G t V := by
  have h := Contact.fitted_localization (t := t) ht hV hr ⟨W,hw,hl⟩
  have hp := Contact.pairs_of_fitted hV hm h
  have hi := h.irreducible (G := G) hν hV ht ho
  have hh := Seam.remove hν hV ht h.unit hm hr hc hp he
  have hs := Slit.physical_circles hν hV ht h.unit hm K hT R hc hi hp he hr
  exact ⟨h.unit,K,T,hT,R,hh,Scale.propagates_of_horizontal hT hh,hm,hr,hs,ho,
    Splitting.local_split (G := G) hV ht h.unit hm hr hh ho hi hp,hp,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
