module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Invariant

/-! A rule for reading the tensor from the temperature, spacing and
field multiplier. The limit is tested again on each zoomed mesh, so
both the patch estimate and the two axial contacts use one rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open Contact (innerRadius project ScalarTest)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

structure Rule (S : LatticeFamily) (K : Set (FieldLaw 2)) (D : ℝ) where
  tensor : ∀ Q, Q ∈ K → Entries
  table : Length.Band → Spacing → Spacing → Table
  positive : 0 < D
  samples : ∀ (Q : FieldLaw 2) (hQ : Q ∈ K) (b : ℕ → Length.Band) (a z : ℕ → Spacing),
    Realization S b a z Q →
      Samples b a z (fun k => table (b k) (a k) (z k)) (tensor Q hQ) D

variable {S : LatticeFamily} {K : Set (FieldLaw 2)} {Q : FieldLaw 2}
    {D η c C : ℝ} (d : Rule S K D)

namespace Rule

/-- The two readings may use any common sequence of microscopic
cell amounts. Their meshes and field units are fixed by the orbit. -/
def Common : Prop :=
  ∀ (Q : FieldLaw 2) (hQ : Q ∈ K) (r : ℝ), ∀ hr : (0:ℝ) < r, ∀ hR : action (Real.log r) Q ∈ K, ∀ hp : 0 < profile Q r,
    ∃ (b : ℕ → Length.Band) (a z : ℕ → Spacing) (X : ℕ → Table), Realization S b a z Q ∧
      Reads b a z (density a X) (d.tensor Q hQ) ∧
      Reads b (zoomMesh r hr ∘ a) (fun k => zoomUnit (z k) hp)
        (density (zoomMesh r hr ∘ a) X) (d.tensor _ hR)

theorem follows (h : d.Common) (hQ : Q ∈ K) (r : ℝ) (hr : 0 < r)
    (hR : action (Real.log r) Q ∈ K) (hp : 0 < profile Q r) (i j : Fin 3) :
    Sphere.Follows Q (fun n l y => d.tensor Q hQ n l y i j)
      (fun n l y => d.tensor _ hR n l y i j) r := by
  obtain ⟨_,_,_,_,hw,hm,hn⟩ := h Q hQ r hr hR hp
  exact density_follows hw.fine hr hp hm hn i j

theorem translates (hQ : Q ∈ K) (hf : Q ∈ family S) (i j : Fin 3) :
    Sphere.Translates (fun n l y => d.tensor Q hQ n l y i j) := by
  obtain ⟨b,a,z,hw⟩ := hf
  exact Reads.translates (d.samples Q hQ b a z hw).reads hw.fine i j

theorem laws (hQ : Q ∈ K) (hf : Q ∈ family S)
    (ho : ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
      Function.Injective (Fin.cons x y) → ∀ B : Stress.Tensor, B.transpose * B = 1 → ∀ i j,
      d.tensor Q hQ n l (B.mulVec ∘ y) i j (B.mulVec x) =
        ∑ a, ∑ b, B i a * B j b * d.tensor Q hQ n l y a b x) :
    Curl.TensorLaw (d.tensor Q hQ) ∧ Motion.Regular (d.tensor Q hQ) ∧
      ∀ r > (0:ℝ), PairSwap (d.tensor Q hQ) r := by
  obtain ⟨b,a,z,hw⟩ := hf
  have h := d.samples Q hQ b a z hw
  exact ⟨⟨ho,h.signs hw.fine,h.traceless hw.fine⟩,
    Reads.regular h.reads hw.fine,Reads.swap h.reads hw.fine⟩

theorem contact (h : d.Common)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ K) (hf : Q ∈ family S) (hi : ∀ t : ℝ, action t Q ∈ K)
    (r : ℝ) (hr : 0 < r) : sameGerm Q (d.tensor Q hQ) r 0 0 := by
  obtain ⟨b,a,z,hw⟩ := hf
  have hp := (hw.strict hS hg hη hc hC).positive
  refine Contact.Observed.same (observed hw.fine d.positive.le r hr hp ?_) hS hw hr
  intro s hs
  have hR := hi (Real.log s)
  have ht : Realization S b (zoomMesh s hs ∘ a) (fun k => zoomUnit (z k) (hp s hs))
      (action (Real.log s) Q) := by
    rw [action,flow,Real.exp_log hs]
    exact hw.dilate hS hg hη hc hs (hp s hs)
  exact ⟨_,d.tensor _ hR,d.samples _ hR _ _ _ ht,d.follows h hQ s hs hR (hp s hs)⟩

end Rule
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root
end
