module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Reset.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Adjoint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Conjugate

/-! The reset on the microscopic layers gives an ambient projection. Its compression
of the square of a smaller local operator again has a nonnegative kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch

open Filter UniqueCFT.Entropy
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra (operators operator Space)
open Equator.Plane (data sample)
open Planar.Recovery.Plane.Hole (Assembly.single_normal)
open Planar.Recovery.Plane.Hole.Project (T T_isStarProjection)
open scoped ComplexOrder

/-- The matrix on the patch is entrywise nonnegative on a set in the ultrafilter. -/
def Bright (V : Ultrafilter Index) (P : Patch) (X : operators Wave.Layer) : Prop :=
  ∀ᶠ p : Index in V, ∃ hs : P.bits p ⊆ Patch.total p, ∃ B : Matrix (P.space p) (P.space p) ℂ,
    X.val p = Wave.onRegion hs B ∧ ∀ i j, 0 ≤ B i j

/-- A contraction represented by nonnegative matrices. -/
def Kernel (V : Ultrafilter Index) (P : Patch) (A : Space V Wave.Layer →L[ℂ] Space V Wave.Layer) : Prop :=
  ∃ X : operators Wave.Layer, Bright V P X ∧ (∀ p, ‖X.val p‖ ≤ 1) ∧ operator V X = A

variable {Y B : Patch} (hy : ∀ p, Y.bits p ⊆ B.bits p) (hb : ∀ p, B.bits p ⊆ Patch.total p)

theorem ring_fit (B Y : Patch) (hb : ∀ p, B.bits p ⊆ Patch.total p) (p : Index) :
    (Y.remove B).bits p ⊆ Patch.total p :=
  (Equator.Plane.block_mono le_rfl Finset.sdiff_subset).trans (hb p)

include hy in
private theorem ring_eq (p : Index) : Y.bits p ∪ (Y.remove B).bits p = B.bits p := by
  simp only [Patch.bits,Patch.remove,Equator.Plane.block_sdiff]
  exact Finset.union_sdiff_of_subset (hy p)

/-- The projection in a layer uses the measured conditional amplitude on the hole. -/
def row (p : Index) (hy : ∀ p, Y.bits p ⊆ B.bits p) (hb : ∀ p, B.bits p ⊆ Patch.total p) :
    Wave.Layer p →L[ℂ] Wave.Layer p :=
  T (Patch.total p) (Y.bits p) (Planar.Recovery.Plane.Hole.Assembly.single (data (sample p.2.1))
    ((hy p).trans (hb p)) (ring_fit B Y hb p))

theorem row_projection (p : Index) : IsStarProjection (row p hy hb) :=
  T_isStarProjection (Assembly.single_normal (data (sample p.2.1)) ((hy p).trans (hb p)) (ring_fit B Y hb p) (Y.disjoint_bits B p))

def rows (hy : ∀ p, Y.bits p ⊆ B.bits p) (hb : ∀ p, B.bits p ⊆ Patch.total p) : operators Wave.Layer :=
  ⟨fun p => row p hy hb,1,fun p => IsStarProjection.norm_le _ (row_projection hy hb p)⟩

variable (V : Ultrafilter Index)

theorem projection : IsStarProjection (operator V (rows hy hb)) :=
  ⟨(Ultra.operator_mul V (.of_forall fun p => (row_projection hy hb p).isIdempotentElem.eq.symm)).symm,
    (Ultra.operator_adjoint V (.of_forall fun p => (row_projection hy hb p).isSelfAdjoint.symm)).symm⟩

theorem kernel : Kernel V B (operator V (rows hy hb)) := by
  refine ⟨rows hy hb,.of_forall fun p => ?_,fun p => IsStarProjection.norm_le _ (row_projection hy hb p),rfl⟩
  change ∃ hs : B.bits p ⊆ Patch.total p, ∃ A : Matrix (UniqueCFT.Entropy.Pattern (B.bits p)) (UniqueCFT.Entropy.Pattern (B.bits p)) ℂ,
    row p hy hb = Wave.onRegion hs A ∧ ∀ i j, 0 ≤ A i j
  rw [← ring_eq hy p]
  exact ⟨_,reset_positive (data (sample p.2.1)) ((hy p).trans (hb p)) (ring_fit B Y hb p) (Y.disjoint_bits B p)⟩

theorem square_kernel {X : operators Wave.Layer} (hX : Wave.On V Y X) (hn : ∀ p, ‖X.val p‖ ≤ 1) :
    let A := operator V X * operator V (rows hy hb)
    Kernel V B (star A * A) := by
  intro A
  have h₁ (p : Index) : ‖X.val p * row p hy hb‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hn p)).trans
      (IsStarProjection.norm_le _ (row_projection hy hb p)))
  let C : operators Wave.Layer := ⟨fun p => X.val p * row p hy hb,1,h₁⟩
  have h₂ (p : Index) : ‖star (C.val p) * C.val p‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_star (C.val p)).trans_le (h₁ p))).trans (h₁ p)
  let D : operators Wave.Layer := ⟨fun p => star (C.val p) * C.val p,1,h₂⟩
  refine ⟨D,?_,h₂,?_⟩
  · filter_upwards [hX] with p hp
    obtain ⟨hs,x,hx⟩ := hp
    change ∃ hw : B.bits p ⊆ Patch.total p, ∃ L : Matrix (UniqueCFT.Entropy.Pattern (B.bits p)) (UniqueCFT.Entropy.Pattern (B.bits p)) ℂ,
      star (X.val p * row p hy hb) * (X.val p * row p hy hb) = Wave.onRegion hw L ∧ ∀ i j, 0 ≤ L i j
    rw [← ring_eq hy p,hx]
    exact ⟨_,sandwiched_positive (data (sample p.2.1)) hs (ring_fit B Y hb p) (Y.disjoint_bits B p) x⟩
  · have hC : operator V C = A := Ultra.operator_mul V (.of_forall fun _ => rfl)
    have hC' : operator V (Recover.dagger C) = star (operator V C) := Ultra.operator_adjoint V (.of_forall fun _ => rfl)
    rw [← hC,← hC']
    exact Ultra.operator_mul V (.of_forall fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch
end
