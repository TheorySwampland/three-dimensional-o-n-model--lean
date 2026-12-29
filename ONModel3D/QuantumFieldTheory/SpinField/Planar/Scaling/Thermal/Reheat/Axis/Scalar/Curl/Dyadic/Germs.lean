module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Germ
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Result

/-! Physical dyadic readings, covariance and compactly supported
curl tests give the vanishing primitive on all conformal members
of a moving-temperature family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ}
    {q : Fin 3 → Space G Δ}

open Infrared.Moving (Chart unitLaw)
open Sphere (Follows Translates)

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    {K : Set (FieldLaw 2)} {F : ∀ Q, Q ∈ K → Entries}

theorem TensorLaw.germs
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ K) (hf : Q ∈ family S) (d : TensorLaw (F Q hQ))
    (ht : ∀ i j, Translates (fun n l y => F Q hQ n l y i j))
    (ha : ∀ r > (0:ℝ), ∀ hR : action (Real.log r) Q ∈ K, ∀ i j,
      Follows Q (fun n l y => F Q hQ n l y i j)
        (fun n l y => F (action (Real.log r) Q) hR n l y i j) r)
    (hw : Orthogonal (F Q hQ))
    (hp : ∀ Δ : ℝ, 1/2 < Δ → Δ < 3/4 → Scales Q Δ → Conformal (componentKernel Q) Δ →
      ∀ h : Chart (unitLaw Q) (componentKernel Q) Δ, ∀ i j,
        Dyadic.Measured h (fun n l y => F Q hQ n l y i j)) :
    Germs Q (F Q hQ) := by
  intro Δ hlo hhi hs hk
  have ho := (Infrared.Sphere.geometry hS hf hs (by linarith only [hlo]) hk).bounded
  obtain ⟨_,_,_,hr⟩ := hf
  have h := Infrared.Moving.chart hr hS hs hk hg hη hc hC ho
  have hsc (i j : Fin 3) : Sphere.Scaled Δ (fun n l y => F Q hQ n l y i j) :=
    Sphere.scaled (A := fun R hR n l y => F R hR n l y i j)
      hS hg hη hc hC (Q := Q) ⟨hQ,⟨_,_,_,hr⟩⟩ hs (ht i j) (fun r hr hR => ha r hr hR i j)
  obtain ⟨u⟩ := d.image h.conformal ho hsc (fun i j => (hp Δ hlo hhi hs hk h i j).reads)
  exact u.primitive h.conformal ho (fun _ => Even.gap hS ⟨_,_,_,hr⟩ hs hlo hk)
    d (hw.closed u h.conformal ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
end
