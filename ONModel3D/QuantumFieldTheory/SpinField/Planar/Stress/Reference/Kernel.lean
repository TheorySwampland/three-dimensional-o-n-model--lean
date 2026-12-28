module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference.Polarization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Antipodal

/-!
# The canonical mixed kernel of a fixed reference pair

All components use the same inverse-integer mesh. Lattice words determine
the mixed correlations at distinct centers. Arbitrary matrix arguments are
evaluated on their symmetric parts before taking limits.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

open Splitting

/-- No convergence assertion is built into the representative. -/
def referenceKernel (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) : ScalarStressKernel 2 (Fin 2) :=
  fun _ l y => limUnder atTop fun k =>
    word ν Δ B z D (integerMesh k) k (referenceSlot ∘ l) (meshSite k ∘ y)

theorem ReferenceValue.eq_referenceKernel (h : ReferenceValue ν Δ B z D G)
    {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor) {y : Config 2 n} (hy : Function.Injective y) :
    G n l y = referenceKernel ν Δ B z D n l y :=
  (h.at_mesh l hy).limUnder_eq.symm

/-- The labels that can actually occur in the lattice limits. -/
def symmetricLabel (l : Fin 2 ⊕ Tensor) : Fin 2 ⊕ Tensor :=
  continuumLabel (label (referenceSlot l))

theorem referenceSlot_symmetricLabel (l : Fin 2 ⊕ Tensor) :
    referenceSlot (symmetricLabel l) = referenceSlot l := by
  cases l with
  | inl _ => rfl
  | inr A =>
    change Slot.tensor (symmetricPart (symmetricPart A)) _ = Slot.tensor (symmetricPart A) _
    rw [symmetricPart_of_symm (symmetricPart_symm A)]

theorem symmetricLabel_allowed {s : Slot} {a : ℕ → Spacing} (hs : Allowed D a s) :
    symmetricLabel (continuumLabel (label s)) = continuumLabel (label s) := by
  cases s with
  | spin _ => rfl
  | tensor A W =>
    change Sum.inr (symmetricPart A) = Sum.inr A
    rw [symmetricPart_of_symm hs.1]
  | probe c X =>
    change Sum.inr (symmetricPart (polarization c)) = Sum.inr (polarization c)
    rw [symmetricPart_of_symm (polarization_symm c)]

theorem basicWidth_referenceSlot (l : Fin 2 ⊕ Tensor) (c : Part) :
    BasicWidth (slotWidth (referenceSlot l) c) := by
  cases l <;> trivial

variable {n : ℕ} {y : Config 2 n}

/-- At the reference slots any basic value limit recovers the canonical
kernel on symmetrized matrix labels. -/
theorem BasicValue.reference_eq (h : BasicValue ν Δ B z D (correlations G))
    (l : Fin n → Fin 2 ⊕ Tensor) (hy : Function.Injective y) :
    referenceKernel ν Δ B z D n l y = G n (symmetricLabel ∘ l) y := by
  have ht := h integerMesh integerMesh_vanishing n (referenceSlot ∘ l)
    (fun _ => allowed_referenceSlot _ _ _) (fun _ => basicWidth_referenceSlot _)
    (fun k => meshSite k ∘ y) y hy (tendsto_meshConfig y)
  simp only [Function.comp_apply, coefficient_referenceSlot, Finset.prod_const_one, one_mul] at ht
  exact ht.limUnder_eq

theorem BasicValue.at_slots (h : BasicValue ν Δ B z D (correlations G))
    {a : ℕ → Spacing} (ha : Vanishing a) (l : Fin n → Fin 2 ⊕ Tensor) (s : Fin n → Slot)
    (hs : ∀ i, Allowed D a (s i)) (hb : ∀ i c, BasicWidth (slotWidth (s i) c))
    (hl : ∀ i, continuumLabel (label (s i)) = symmetricLabel (l i))
    (hc : ∀ i, coefficient D (s i) = 1) (x : ℕ → Fin n → Site)
    (hy : Function.Injective y) (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => word ν Δ B z D (a k) k s (x k)) atTop
      (𝓝 (referenceKernel ν Δ B z D n l y)) := by
  rw [h.reference_eq l hy]
  have he : continuumLabel ∘ (label ∘ s) = symmetricLabel ∘ l := funext hl
  simpa only [hc, Finset.prod_const_one, one_mul, correlations, he] using
    h a ha n s hs hb x y hy hx

theorem BasicValue.reference (h : BasicValue ν Δ B z D (correlations G)) :
    ReferenceValue ν Δ B z D (referenceKernel ν Δ B z D) := by
  intro m l x y hy hx
  exact h.at_slots integerMesh_vanishing l (referenceSlot ∘ l)
    (fun _ => allowed_referenceSlot _ _ _) (fun _ => basicWidth_referenceSlot _)
    (fun _ => rfl) (fun _ => coefficient_referenceSlot _ _) x hy hx

/-- All symmetric tensor slots and all calibrated probes read the same
values after passing to this representative. -/
theorem BasicValue.canonical (h : BasicValue ν Δ B z D (correlations G)) :
    BasicValue ν Δ B z D (correlations (referenceKernel ν Δ B z D)) := by
  intro a ha m s hs hw x y hy hx
  have he : symmetricLabel ∘ (continuumLabel ∘ (label ∘ s)) =
      continuumLabel ∘ (label ∘ s) := funext fun i => symmetricLabel_allowed (hs i)
  rw [correlations, h.reference_eq _ hy, he]
  exact h a ha m s hs hw x y hy hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
