module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Generation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Global.Opening.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Global.Opening.Result

/-! Open-set multiplication and line separation control products in
two disjoint windows. With the identity as the exterior operator they
give generation by smaller windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter Set
open Equator.Loop.Time Equator.Loop.Time.Light
open Light.Plane (At)
open Equator.Contact.Outer.Multiply (Opens Lines Boxes Supported supported_one_empty)

variable {V : Ultrafilter Index} {t : ℕ → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer}

def SeparatedProducts (t : ℕ → ℝ) (J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) : Prop :=
  ∀ {D E : Set ℂ}, IsOpen D → IsOpen E → Bornology.IsBounded D → Bornology.IsBounded E →
    Disjoint (closure D) (closure E) →
    ∀ {p q : Light.Patch}, At V t D p → At V t E q → ∀ X Y,
      Light.Wave.On V p X → Light.Wave.On V q Y →
      Equator.Contact.Outer.Multiply.Local J (rectNet t J D)
        (Light.Ultra.operator V Y) (Light.Ultra.operator V X)

theorem products_of_open (ho : Opens J (rectNet t J) t) (hl : Lines J t) :
    SeparatedProducts t J := by
  have hB : Boxes J t := ho.boxes (rectNet_mono t J) hl
  intro D E hD _ _ _ hd P Q hP hQ X Y hX hY
  obtain ⟨K,hK,hKD,hPK⟩ := hP
  obtain ⟨R,hR,hRE,hQR⟩ := hQ
  exact ho hD hK hKD hR (hd.mono_right (hRE.trans subset_closure))
    (Equator.Contact.Outer.Multiply.Magnetic.Cover.self (rectNet_mono t J) hD)
    (Supported.of_on hX hPK) (Supported.of_on hY hQR) (Or.inr hB)

theorem generation_of_open (ho : Opens J (rectNet t J) t) (hl : Lines J t) :
    Generation t J := by
  have hB : Boxes J t := ho.boxes (rectNet_mono t J) hl
  intro E M hE hM
  apply broadNet_le.mpr
  intro P X hP hX
  obtain ⟨K,hK,hKE,hPK⟩ := hP
  have hz : Disjoint (closure E) (∅ : Set ℂ) := Set.disjoint_empty _
  exact (ho hE hK hKE isCompact_empty hz hM
    (Supported.of_on hX hPK) supported_one_empty (Or.inr hB)).mem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
