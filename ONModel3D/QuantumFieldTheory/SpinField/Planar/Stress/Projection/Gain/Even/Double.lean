module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Energy
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Product angle measure in the reflection coordinates
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory NonGaussian WallGate
open XY.Current (internalBonds mem_internal internal_mono)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology



namespace Half

variable (D : Half)

def leftIn (i : ↥D.left) : ↥D.full := ⟨i.val, D.left_full i.property⟩

def rightIn (i : ↥D.left) : ↥D.full := ⟨D.flip i.val, D.flip_full i.property⟩

theorem in_ne (i j : ↥D.left) : D.leftIn i ≠ D.rightIn j := by
  intro h
  have he : i.val = D.flip j.val := congrArg Subtype.val h
  exact Finset.disjoint_left.mp D.disjoint i.property
    (Finset.mem_image.mpr ⟨_, j.property, he.symm⟩)

def halves : ↥D.left ⊕ ↥D.left ≃ ↥D.full :=
  Equiv.ofBijective (Sum.elim D.leftIn D.rightIn) (by
    constructor
    · rintro (i|i) (j|j) he
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun i : ↥D.full => i.val) he))
      · exact (D.in_ne _ _ he).elim
      · exact (D.in_ne _ _ he.symm).elim
      · exact congrArg Sum.inr (Subtype.ext (D.flip_injective (congrArg Subtype.val he)))
    · intro i
      rcases Finset.mem_union.mp i.property with h | h
      · exact ⟨.inl ⟨_, h⟩, rfl⟩
      · exact ⟨.inr ⟨_, D.mem_right.mp h⟩, Subtype.ext (D.flip_flip i.val)⟩)

def join : Pair ↥D.left ≃ᵐ (↥D.full → Circle) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ => Circle)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => Circle) D.halves)

theorem preserving :
    MeasurePreserving D.join ((XY.product ↥D.left).prod (XY.product ↥D.left)) (XY.product ↥D.full) :=
  (measurePreserving_piCongrLeft (fun _ => XY.uniform) D.halves).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : ↥D.left ⊕ ↥D.left => XY.uniform))

@[simp] theorem join_left (z : Pair ↥D.left) (i : ↥D.left) :
    D.join z (D.leftIn i) = z.1 i := by
  change D.join z (D.halves (.inl i)) = _
  rw [join, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

@[simp] theorem join_right (z : Pair ↥D.left) (i : ↥D.left) :
    D.join z (D.rightIn i) = z.2 i := by
  change D.join z (D.halves (.inr i)) = _
  rw [join, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem extend (u : ↥D.full → Circle) : ∃ f : Site → Circle, ∀ i : ↥D.full, f i.val = u i := by
  refine ⟨fun x => if h : x ∈ D.full then u ⟨x, h⟩ else 1, fun i => ?_⟩
  exact dite_eq_left i.property

theorem weight (u : ↥D.full → Circle) :
    siteWeight D.full u =
      siteWeight D.left (u ∘ D.leftIn) * siteWeight D.left (u ∘ D.rightIn) *
        Real.exp (seam (region D.left D.face) betaChi (u ∘ D.leftIn, u ∘ D.rightIn)) := by
  obtain ⟨f, hf⟩ := D.extend u
  rw [← funext hf, siteWeight_eq, D.full_energy, Real.exp_add, Real.exp_add,
    ← siteWeight_eq, ← siteWeight_eq]
  rfl

theorem weight_join (z : Pair ↥D.left) :
    siteWeight D.full (D.join z) =
      siteWeight D.left z.1 * siteWeight D.left z.2 *
        Real.exp (seam (region D.left D.face) betaChi z) := by
  rw [D.weight, show D.join z ∘ D.leftIn = z.1 from funext (D.join_left z),
    show D.join z ∘ D.rightIn = z.2 from funext (D.join_right z)]

theorem kept_left (u : ↥D.full → Circle) :
    graphWeight (Angle.start D.full) (Angle.stop D.full) (Hole.kept D.full D.left) u =
      siteWeight D.left (u ∘ D.leftIn) := by
  obtain ⟨f, hf⟩ := D.extend u
  rw [← funext hf, kept_eq D.left_full, ← siteWeight_eq]
  rfl

theorem partition :
    (∫ u, siteWeight D.full u ∂XY.product ↥D.full) =
      coupled (region D.left D.face) betaChi (siteWeight D.left) (siteWeight D.left) := by
  rw [← D.preserving.integral_comp' (siteWeight D.full)]
  exact integral_congr_ae (.of_forall D.weight_join)

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even
end
