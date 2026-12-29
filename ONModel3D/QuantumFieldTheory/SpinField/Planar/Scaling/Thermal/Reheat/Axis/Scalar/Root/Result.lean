module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Words
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Packets
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Patch

/-! One microscopic tensor rule determines the Euclidean data
and all unit packets on a thermal orbit. The local representative
at a scaling law is obtained from the very same Gibbs samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Rule

open Critical Critical.Interaction QFTInfra.Foundation
open Infrared (cluster)
open UniqueCFT.Modular.Inclusion

variable {S : LatticeFamily} {P : FieldLaw 2} {G : ℝ → ℝ} {D η c C : ℝ}
    (d : Rule S (cluster P G) D)
    (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ho : Orbit P G η) (hsub : cluster P G ⊆ family S)
    (hd : d.Common)
    (ht : ∀ Q hQ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
      Function.Injective (Fin.cons x y) → ∀ B : Stress.Tensor, B.transpose * B = 1 → ∀ i j,
      d.tensor Q hQ n l (B.mulVec ∘ y) i j (B.mulVec x) =
        ∑ a, ∑ b, B i a * B j b * d.tensor Q hQ n l y a b x)
    (hw : ∀ Q hQ, Motion.Response Q (d.tensor Q hQ))

include hS hg hc hC ho hsub hd ht hw in
theorem euclidean (Q : FieldLaw 2) (hQ : Q ∈ cluster P G) :
    Plate.Euclidean Q (d.tensor Q hQ) := by
  have hf := hsub hQ
  obtain ⟨hl,hr,he⟩ := d.laws hQ hf (ht Q hQ)
  refine ⟨hl,hr,hw Q hQ,he,
    d.contact hd hS hg ho.strict.gap hc hC hQ hf (ho.invariant hQ),?_⟩
  intro Δ _ _ hs _ g i j
  have hsc : Sphere.Scaled Δ (fun n l y => d.tensor Q hQ n l y i j) :=
    Sphere.scaled (A := fun R hR n l y => d.tensor R hR n l y i j)
    hS hg ho.strict.gap hc hC (Q := Q) ⟨hQ,hf⟩ hs (d.translates hQ hf i j)
    (fun r hr hR => d.follows hd hQ r hr hR ((ho.cluster_strict hQ).2.positive _ hr) i j)
  obtain ⟨b,a,z,h⟩ := hf
  exact Forecast.measured hS h hg ho.strict.gap hc hC hs g d.positive
    (d.samples Q hQ b a z h) i j hsc

variable (hv : d.Visible) (B : ∀ Q ∈ cluster P G, Reflection Q)
    (hx : ∀ Q hQ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
      Function.Injective (Fin.cons x y) → ∀ i j, ContDiffAt ℝ 1 (d.tensor Q hQ n l y i j) x)

def measurements : Plate.Measurements (cluster P G) D where
  chart := B
  tensor := d.tensor
  positive := d.positive
  packets := by
    have : TopologicalSpace.MetrizableSpace (cluster P G) := ho.metrizable
    exact d.packets hS hg ho.strict.gap hc hsub hv B
  translates Q hQ := d.translates hQ (hsub hQ)
  follows Q hQ r hr hR := d.follows hd hQ r hr hR ((ho.cluster_strict hQ).2.positive _ hr)
  regular := hx

def familyTensor : TensorFamily (cluster P G) (192*D) :=
  (d.measurements hS hg hc ho hsub hd hv B hx).build hS hg hc hC ho hsub

include ht hw in
theorem recorded {V : cluster P G → Type} [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℂ (V x)] [∀ x, CompleteSpace (V x)]
    {H : ∀ x, Ground (V x)}
    (X : Experiments (d.familyTensor hS hg hc hC ho hsub hd hv B hx) H) :
    Recorded (d.familyTensor hS hg hc hC ho hsub hd hv B hx) :=
  (d.measurements hS hg hc ho hsub hd hv B hx).complete hS hg hc hC ho hsub
    (d.euclidean hS hg hc hC ho hsub hd ht hw) X

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Rule
end
