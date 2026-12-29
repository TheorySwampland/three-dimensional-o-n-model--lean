module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Seam.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Slit.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Orientation.Recovery

/-! Horizontal generation and the moving source on the original lattice orientation. -/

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

theorem Seam.remove [TopologicalSpace.SeparableSpace H] {l : Filter Index} [l.NeBot]
    (hν : IsFreeBoundaryState betaChi ν) (hv : l ≤ Light.mesh U)
    (ht : Tendsto t U atTop) (hΩ : ‖G.vacuum‖ = 1)
    (hm : PlanarLocal (planeNet G.net)) (hr : PlanarRigid G.vacuum (planeNet G.net))
    (hc : Notch.Compatible (planeNet G.net) G.net)
    (hp : Pairs G.vacuum (planeNet G.net) t l)
    (he : Enlargement G.vacuum (planeNet G.net) t l) :
    HorizontalRemoval G.net :=
  horizontal hc hr (diameter hν ht hv hΩ hm hp he)

def Source.of_plane [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) (K : Kinematics G) (T : Translation H)
    (hT : T.Covariant G.net.alg) (R : RailMotion G.net G.vacuum 0)
    (hm : PlanarLocal (planeNet G.net))
    (hr : PlanarRigid G.vacuum (planeNet G.net))
    (hc : Notch.Compatible (planeNet G.net) G.net)
    (hs : ∀ r : ℝ, 0 < r → CircleCover (planeNet G.net) r)
    (ho : Notch.Outer (planeNet G.net))
    (W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer)
    (hw : W G.vacuum = vector V Light.Wave.state)
    (hl : ∀ {A : Set ℂ}, IsOpen A → Window A → ∀ P : Patch,
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V,
        ∀ a ∈ Contact.test t (fun _ => (1,0)) A p.1 p.2.1, ∀ b,
          ‖position (1,0) b - position (1,0) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) →
      Localized V W P (planeNet G.net A))
    (he : Enlargement G.vacuum (planeNet G.net) t V) : Source G t V := by
  have h := Contact.localization (t := t) ht hV hr ⟨W,hw,hl⟩
  have hp := Contact.pairs_of_localized (Ω := G.vacuum) (t := t) hV hm h
  exact of_localization hν hV ht K T hT R (Seam.remove hν hV ht h.unit hm hr hc hp he)
    hm hr hs ho h he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
