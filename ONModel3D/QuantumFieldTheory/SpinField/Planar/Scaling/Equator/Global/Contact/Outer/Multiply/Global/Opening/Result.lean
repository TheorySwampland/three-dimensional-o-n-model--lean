module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Global.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Generation

/-! Rectangular and compact multiplication, and local generation,
follow from the open-region property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Critical Filter MeasureTheory Set Metric StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Plane.Bridge (Config)
open Loop.Time.Light
open Loop.Time.Light.Plane (At realize localNet localNet_mono observe)
open Recovery.Plane.Local (rectangle)
open scoped Topology

variable {V : Ultrafilter Index} {t : ℕ → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S₀ : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {N : Set ℂ → VonNeumannAlgebra H}

/-- A monotone net covers an open set by its own algebra. -/
theorem Magnetic.Cover.self (hN : Monotone N) {E : Set ℂ} (hE : IsOpen E) :
    Magnetic.Cover N E (N E) := by
  intro K hK hKE
  obtain ⟨d,hd,hsub⟩ := hK.exists_thickening_subset_open hE hKE
  refine ⟨d,hd,fun z hz => hN ?_⟩
  intro x hx
  exact hsub (mem_thickening_iff.mpr ⟨z,hz,hx⟩)

/-- Using a rectangle as the outside support upgrades line separation to
multiplicativity between any rectangle and a disjoint compact set. -/
theorem Opens.boxes (hO : Opens S₀ N t) (hN : Monotone N) (hL : Lines S₀ t) :
    Boxes S₀ t := by
  intro a b K hK hd
  let R := rectangle a b
  have hR : IsCompact R := Recovery.Plane.Contact.compact_rectangle a b
  have hsub : K ⊆ Rᶜ := fun _ hx hR' => Set.disjoint_left.mp hd hR' hx
  obtain ⟨d,hd₀,hmargin⟩ := hK.exists_cthickening_subset_open hR.isClosed.isOpen_compl hsub
  let E := thickening d K
  have hE : IsOpen E := isOpen_thickening
  have hKE : K ⊆ E := self_subset_thickening hd₀ K
  have hsep : Disjoint (closure E) R := Set.disjoint_left.mpr fun _ hx hR' =>
    hmargin (closure_thickening_subset_cthickening d K hx) hR'
  have hM : Grid.Method S₀ t R := Or.inl ⟨hL,a,b,rfl⟩
  exact (show Separates S₀ t K R from fun _ _ hx hy =>
    (hO hE hK hKE hR hsep (Magnetic.Cover.self hN hE) hx hy hM).product).symm

private theorem supported_one_empty :
    Supported V t (∅ : Set ℂ) (1 : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer) := by
  let P : Patch := fun _ _ => ∅
  have hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p := .of_forall fun p => by
    simp [Patch.bits,P]
  exact ⟨P,hP,(region V P hP).one_mem,.of_forall fun _ x hx => (Finset.notMem_empty x hx).elim⟩

variable {ν : ProbabilityMeasure Config} {U : Ultrafilter ℕ}
    {hν : IsFreeBoundaryState betaChi ν} {hV : (V : Filter Index) ≤ mesh U} {ht : Tendsto t U atTop}

/-- The open-region property provides the physical separated product
identity for arbitrary compact readings in the prescribed windows. -/
theorem Opens.separatedProducts
    (hO : Opens (realize hν hV ht) (localNet hν hV ht) t)
    (hB : Boxes (realize hν hV ht) t) : Outer.SeparatedProducts hν hV ht := by
  intro D E hD _ _ _ hd P Q hP hQ X Y hX hY
  obtain ⟨K,hK,hKD,hPK⟩ := hP
  obtain ⟨R,hR,hRE,hQR⟩ := hQ
  exact hO hD hK hKD hR (hd.mono_right (hRE.trans subset_closure))
    (Magnetic.Cover.self (localNet_mono hν hV ht) hD)
    (Supported.of_on hX hPK) (Supported.of_on hY hQR) (Or.inr hB)

/-- An empty outside reading leaves the local membership conclusion. -/
theorem Opens.generation
    (hO : Opens (realize hν hV ht) (localNet hν hV ht) t)
    (hB : Boxes (realize hν hV ht) t) : Loop.Time.Lower.Surface.Generation hν hV ht := by
  intro E M hE hM
  apply (Loop.Time.Light.Plane.compactNet_le hν hV ht).mpr
  intro P X hP hX
  obtain ⟨K,hK,hKE,hPK⟩ := hP
  rw [← Loop.Time.Light.Plane.realize_observe]
  have hz : Disjoint (closure E) (∅ : Set ℂ) := Set.disjoint_empty _
  exact (hO hE hK hKE isCompact_empty hz hM
    (Supported.of_on hX hPK) supported_one_empty (Or.inr hB)).mem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
