module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Localization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Propagation.Horizontal

/-! Construct the moving-radius source from localization and outer comparison on one plane. -/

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

def Source.of_localization [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) (K : Kinematics G) (T : Translation H)
    (hT : T.Covariant G.net.alg) (R : RailMotion G.net G.vacuum 0)
    (hh : HorizontalRemoval G.net) (hm : PlanarLocal (planeNet G.net))
    (hr : PlanarRigid G.vacuum (planeNet G.net))
    (hc : ∀ r : ℝ, 0 < r → CircleCover (planeNet G.net) r)
    (ho : Notch.Outer (planeNet G.net))
    (hl : Localization G.vacuum (planeNet G.net) t V)
    (he : Enlargement G.vacuum (planeNet G.net) t V) : Source G t V := by
  have hp := Contact.pairs_of_localized (Ω := G.vacuum) (t := t) hV hm hl
  exact ⟨hl.unit,K,T,hT,R,hh,Scale.propagates_of_horizontal hT hh,hm,hr,hc,ho,
    Splitting.local_split (G := G) hV ht hl.unit hm hr hh ho
      (hl.irreducible hν hV ht ho) hp,hp,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
