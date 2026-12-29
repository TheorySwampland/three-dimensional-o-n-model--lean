module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Germ
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Result

/-! The local mixed measurements determine all radial states.
Their degree, trace and symmetry follow from Euclidean identities
on scalar-valued readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Stress (magneticExtension Tensor)
open Stress.Insertion.Radial (Word)
open Stress.Insertion.Radial.Mirror (Balanced)
open Infrared.Moving (Chart unitLaw)

def entry (F : Entries) (i j : Fin 3) : ScalarEntries := fun n l y => F n l y i j

structure Mixed (μ : FieldLaw 2) (F : Entries) (A : ScalarEntries) : Prop where
  tensor : ∀ i j, Local μ (entry F i j)
  scalar : Local μ A
  trace : ∀ a : Word, ∑ i, F a.length a.label a.outer i i 0 = 0
  fixed : ∀ (a : Word) (B : Tensor), B.transpose * B = 1 →
    A a.length a.label (B.mulVec ∘ a.outer) 0 = A a.length a.label a.outer 0
  parity : ∀ a : Word, ¬Balanced a.label → A a.length a.label a.outer 0 = 0
  derivative : ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n)
    (x : Point 2), Function.Injective (Fin.cons x y) → ∀ j,
    fderiv ℝ (A n l y) x (Rotation.axis j) =
      ∑ i, fderiv ℝ (F n l y i j) x (Rotation.axis i)

variable {μ : FieldLaw 2} {K : Kernel 2} {F : Entries} {A : ScalarEntries}
    {Q : FieldLaw 2} {S : LatticeFamily} {η c C Δ : ℝ}

theorem Mixed.primitive (d : Mixed μ F A) (h : Chart μ K Δ)
    (hF : ∀ i j, Scaled Δ (entry F i j)) (hA : Scaled Δ A) :
    Nonempty (Primitive (magneticExtension K) Δ F) := by
  obtain ⟨v,hv⟩ := d.scalar.reads h
  choose T ht using fun i j => (d.tensor i j).reads h
  have hdim := hv.degree h.conformal h.bounded hA
  have hdeg (i j : Fin 3) := (ht i j).degree h.conformal h.bounded (hF i j)
  exact ⟨{
    tensor := T
    scalar := v
    value := A
    trace := Reads.trace (fun i => ht i i) d.trace
    degree := hdeg
    dimension := hdim
    fixed := hv.fixed h.conformal d.fixed
    internal := hv.internal d.parity
    entries := fun l y x hi i j =>
      (ht i j).value h.conformal h.bounded (hdeg i j) (hF i j) l y x hi
    readings := hv.value h.conformal h.bounded hdim hA
    derivative := d.derivative
  }⟩

theorem Mixed.germs (d : Mixed (unitLaw Q) F A) (hS : IsRawField S)
    (hQ : Q ∈ family S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hF : ∀ Δ : ℝ, Scales Q Δ → ∀ i j, Scaled Δ (entry F i j))
    (hA : ∀ Δ : ℝ, Scales Q Δ → Scaled Δ A) : Germs Q F := by
  intro Δ hlo _ hs hk
  have ho := (Infrared.Sphere.geometry hS hQ hs (by linarith only [hlo]) hk).bounded
  obtain ⟨_,_,_,h⟩ := hQ
  exact d.primitive (Infrared.Moving.chart h hS hs hk hg hη hc hC ho) (hF _ hs) (hA _ hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere
end
