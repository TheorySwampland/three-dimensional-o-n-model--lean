module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Test

/-! Testing a Borel function of a finite table against a reflected word determines the same radial vector at every radius and on either side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Multiple.Expansion.Window ProbabilityTheory Filter
open Stress.Shear.Net.Window (Atom radial)
open Uniqueness.Rank.Radial.Wall.Read (atom)

variable {ι : Type} [Fintype ι] {A : Table ι} {g : ℝ → ℝ} {r : Spacing} {v : Hall K Δ}

def Reads (Q : FieldLaw 2) (A : Table ι) (g : ℝ → ℝ) (v : Hall K Δ) : Prop :=
  ∀ b : Atom, ⟪v,radial K Δ b.val⟫ =
    ∫ ω, g (A.value ω) * (b.val.invert Δ).value ω ∂Q.toMeasure

variable (s : Data Q K Δ)

theorem inner_reads (ha : A.valid) (hg : Measurable g)
    (P : Inner Q 0 r) (hp : (P : Ambient Q) =ᵐ[Q.toMeasure] g ∘ (A.place Δ r 0).value) :
    Reads Q A g (inward s 0 r P) := by
  intro b
  rw [← inward_inner]
  refine (inner_ae hp (Law.product_ae s.products ((b.val.invert Δ).place Δ r 0).tests)).trans ?_
  exact joint_product ha.good (b.property.1.invert Δ) (placeTest Δ r 0)
    (fun _ h => Block.place_law s.covariance h.compact r 0) hg

theorem outer_reads (ha : A.valid) (hg : Measurable g) (F : Outer s 0 r)
    (hf : (F : Ambient Q) =ᵐ[Q.toMeasure] g ∘ ((A.invert Δ).place Δ r 0).value) :
    Reads Q A g (outward s 0 r F) := by
  intro b
  rw [← outward_inner]
  refine (inner_ae hf (Law.product_ae s.products (b.val.place Δ r 0).tests)).trans ?_
  refine (joint_product (ha.good.invert Δ) b.property.1 (placeTest Δ r 0)
    (fun _ h => Block.place_law s.covariance h.compact r 0) hg).trans ?_
  have he := joint_product ha.good (b.property.1.invert Δ) (kelvin Δ)
    (fun _ h => Block.invert_law s.covariance h) hg
  change (∫ ω, g ((A.invert Δ).value ω) * ((b.val.invert Δ).invert Δ).value ω
    ∂Q.toMeasure) = _ at he
  rw [Block.invert_twice b.property.1] at he
  exact he

include s in
theorem reads_unique {w : Hall K Δ} (hv : Reads Q A g v) (hw : Reads Q A g w) : v = w :=
  equal_of_reads s.conformal fun a => (hv (atom a)).trans (hw (atom a)).symm

include s in
theorem placement_law (ha : A.valid) (hg : Measurable g) (r : Spacing) :
    IdentDistrib (g ∘ A.value) (g ∘ (A.place Δ r 0).value) Q.toMeasure Q.toMeasure ∧
    IdentDistrib (g ∘ A.value) (g ∘ ((A.invert Δ).place Δ r 0).value) Q.toMeasure Q.toMeasure := by
  have hp := fun (B : Table ι) (h : B.good) => joint_table h (placeTest Δ r 0)
    (fun _ h => Block.place_law s.covariance h.compact r 0)
  have hi := joint_table ha.good (kelvin Δ) (fun _ h => Block.invert_law s.covariance h)
  exact ⟨(hp A ha.good).comp hg,(hi.trans (hp _ (ha.good.invert Δ))).comp hg⟩

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
