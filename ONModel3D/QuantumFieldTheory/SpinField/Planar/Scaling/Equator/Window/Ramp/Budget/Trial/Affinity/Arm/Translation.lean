module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Union
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Stationary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge

/-! Translation of a two-color table, its components and the finite-volume law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open XY.Current (internalBonds)

open XY.Current (moveBond mem_internal)
open Classical

variable {x y z : Site} {A U B : Finset Site} {i : Fin 2}

def bonds (x : Site) (A : Finset Site) :
    ↥(internalBonds A) ≃ ↥(internalBonds (move x A)) :=
  (moveBond x).subtypeEquiv fun e => by
    have ht : target (moveBond x e) = x + target e := add_assoc _ _ _
    rw [mem_internal, mem_internal, ht, mem_move]
    exact and_congr (mem_move x e.1).symm Iff.rfl

def center (x : Site) (A : Finset Site) : BondState (move x A) ≃ BondState A :=
  Equiv.arrowCongr (Equiv.refl _) (Equiv.arrowCongr (bonds x A).symm (Equiv.refl _))

variable {ω : BondState (move x A)}

private theorem away (h : connected (center x A ω) i y z) :
    connected ω i (x + y) (x + z) := by
  induction h with
  | rel _ _ he =>
    obtain ⟨e, he', rfl, rfl⟩ := he
    exact Relation.EqvGen.rel _ _ ⟨bonds x A e, he', rfl, add_assoc _ _ _⟩
  | refl => exact Band.refl _ _ _
  | symm _ _ _ ih => exact Band.symm ih
  | trans _ _ _ _ _ ih ih' => exact Band.trans ih ih'

private theorem back (h : connected ω i y z) :
    connected (center x A ω) i (-x + y) (-x + z) := by
  induction h with
  | rel _ _ he =>
    obtain ⟨e, he', rfl, rfl⟩ := he
    obtain ⟨e, rfl⟩ := (bonds x A).surjective e
    change connected _ _ (-x + (x + e.val.1)) (-x + target (moveBond x e.val))
    rw [show target (moveBond x e.val) = x + target e.val from add_assoc _ _ _,
      neg_add_cancel_left, neg_add_cancel_left]
    exact Relation.EqvGen.rel _ _ ⟨e, he', rfl, rfl⟩
  | refl => exact Band.refl _ _ _
  | symm _ _ _ ih => exact Band.symm ih
  | trans _ _ _ _ _ ih ih' => exact Band.trans ih ih'

theorem centered_connected :
    connected (center x A ω) i y z ↔ connected ω i (x + y) (x + z) :=
  ⟨away, fun h => by simpa only [neg_add_cancel_left] using back h⟩

theorem centered_double :
    Double U B (center x A ω) i ↔ Double (move x U) (move x B) ω i := by
  constructor
  · rintro ⟨y, hy, z, hz, hn, ⟨a, ha, hya⟩, b, hb, hzb⟩
    exact ⟨x + y, (mem_move x _).mpr hy, x + z, (mem_move x _).mpr hz,
      fun h => hn (centered_connected.mpr h), ⟨x + a, (mem_move x _).mpr ha, away hya⟩,
      x + b, (mem_move x _).mpr hb, away hzb⟩
  · rintro ⟨y, hy, z, hz, hn, ⟨a, ha, hya⟩, b, hb, hzb⟩
    obtain ⟨y, hy', rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨z, hz', rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hb
    exact ⟨y, hy', z, hz', fun h => hn (away h), ⟨a, ha', centered_connected.mpr hya⟩,
      b, hb', centered_connected.mpr hzb⟩

theorem centered_kernel (σ : SpinConfiguration 2) :
    kernel (center x A ω) (shift x σ) = kernel ω σ := by
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Fintype.prod_equiv (bonds x A) _ _ fun e => ?_
  have he : target (bonds x A e).val = x + target e.val := add_assoc _ _ _
  unfold opening
  rw [he]
  rfl

theorem loss_move (x : Site) (Λ A U B : Finset Site) :
    loss (move x Λ) (move x A) (move x U) (move x B) = loss Λ A U B := by
  unfold loss
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (center x A) _ _ fun ω => ?_
  have he : Bad U B (center x A ω) ↔ Bad (move x U) (move x B) ω :=
    forall_congr' fun _ => centered_double
  simp only [he, XY.freeLaw, ContactGrid.aligned_exterior]
  congr 1
  rw [← WallGate.shifted_integral (continuous_kernel (center x A ω)).measurable x Λ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun σ => (centered_kernel σ).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
