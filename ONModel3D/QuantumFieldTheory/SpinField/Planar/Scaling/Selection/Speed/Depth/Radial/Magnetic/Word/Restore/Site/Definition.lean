module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Normalization
import Mathlib.Tactic.Positivity

/-! A bounded magnetic tag at any physical site and scale. Both the rounded
readout and the exact point approximation use the same reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus (band within beyond)
open Letter.Packet.Field.Plane.Vertex (affine)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second)
open scoped Topology Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2}
    {W : Reader (A × Recovery.Letter.Tag.Bits)} {δ C : ℝ}
    {x y : Point 2} {r : Spacing} {i : Fin 2} {R : ℝ}

def unit : Spacing := ⟨1,one_pos⟩

def zoom (n : ℕ) : Spacing := ⟨((n:ℝ)+1)⁻¹,inv_pos.mpr (by positivity)⟩

def motif (W : Reader (A × Tag.Bits)) (δ : ℝ) (x : Point 2) (r : Spacing) (i : Fin 2) :=
  Spherical.Cell.value W i ∘ affine δ x r

def shadow (μ : FieldLaw 2) (f : Field 2 → ℝ) (y : Point 2) (R : ℝ) :=
  μ.toMeasure[f | info (band y R)]

def point (μ : FieldLaw 2) (W : Reader (A × Tag.Bits)) (δ ℓ D : ℝ) (x : Point 2)
    (r : Spacing) (i : Fin 2) (y : Point 2) (R : ℝ) :=
  ((D/r.val)^δ / ℓ) • shadow μ (motif W δ x r i) y R

def Budget (μ : FieldLaw 2) (W : Reader (A × Tag.Bits)) (δ C : ℝ) : Prop :=
  ∀ (x y : Point 2) (r : Spacing) (i : Fin 2) (R : ℝ),
    64*r.val ≤ R → 8*Critical.Interaction.radius (x-y) ≤ R →
    Second μ.toMeasure ((R/r.val)^δ • shadow μ (motif W δ x r i) y R) C

theorem motif_le (ω : Field 2) : |motif W δ x r i ω| ≤ 1 :=
  Spherical.Cell.value_le ..

theorem motif_measurable : Measurable (motif W δ x r i) :=
  (Spherical.Cell.value_measurable W i).comp
    ((Thermal.Bond.Single.field δ r).continuous.measurable.comp
      (Letter.Packet.Field.Annulus.measurable_move x))

theorem shadow_le {f : Field 2 → ℝ} (h : ∀ ω, |f ω| ≤ 1) :
    ∀ᵐ ω ∂μ.toMeasure, |shadow μ f y R ω| ≤ 1 := by
  simp only [shadow,← Real.norm_eq_abs]
  exact ae_bdd_norm_condExp_of_ae_bdd_norm
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (h ω))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
