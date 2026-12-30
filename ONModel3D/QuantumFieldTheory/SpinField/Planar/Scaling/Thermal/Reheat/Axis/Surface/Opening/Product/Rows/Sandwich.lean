module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Sandwich
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Sandwich

/-! Read the finite sandwich in the law of each thermal row.
Uniform operator bounds on its factors pass to the ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Matrix
open Equator.Contact.Outer.Multiply.Rows
open Equator.Plane (Bit block layer)
open scoped Matrix.Norms.L2Operator
open scoped Topology

variable (β : ℕ → Band) {A P : Sites} (ha : ∀ i, A i ⊆ P i) (k : ℕ → ℕ)
  {I : Type} [DecidableEq I] (a : ∀ i, Entry.Head (A i) (P i) (k i) → I)

def referenceTable : Table (low P k) where
  matrix p := referenceAt (XY.freeState (β p.1)) (ha p.1) (k p.1)
  bounded := ⟨1,fun p => referenceAt_norm (XY.freeState (β p.1)) (ha p.1) (k p.1)⟩

def factorTable {r : ℝ} (hr : 0 < r) (T : Table (low A k)) (i j : I) : Table (low P k) where
  matrix p := diagonal (insertionFactor (XY.freeState (β p.1)) (ha p.1) (k p.1) (a p.1) r (T.matrix p) i j)
  bounded := by
    obtain ⟨C,hC⟩ := T.bounded
    refine ⟨C / r / r,fun p => ?_⟩
    rw [l2_opNorm_diagonal]
    have hC₀ := (norm_nonneg (T.matrix p)).trans (hC p)
    have h₀ := div_nonneg (div_nonneg hC₀ hr.le) hr.le
    refine (pi_norm_le_iff_of_nonneg h₀).mpr fun w => ?_
    rw [insertionFactor,norm_mul]
    refine (mul_le_mul_of_nonneg_left
      (norm_insertionMask_le_one ha k a p.1 i w) (norm_nonneg _)).trans ?_
    rw [mul_one]
    exact (norm_insertionCoefficient_le (XY.freeState (β p.1)) (k p.1) (a p.1) hr (T.matrix p) _ i j).trans
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hC p) hr.le) hr.le)

variable [Fintype I]

def insertionTable {r : ℝ} (hr : 0 < r) : Table (low P k) where
  matrix p := insertion (XY.freeState (β p.1)) (ha p.1) (k p.1) (a p.1) r
  bounded := ⟨1,fun p => insertion_norm (XY.freeState (β p.1)) (ha p.1) (k p.1) (a p.1) hr⟩

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}

theorem sandwich (hV : (V : Filter Index) ≤ mesh U) {r : ℝ} (hr : 0 < r)
    (T : Table (low A k)) :
    (insertionTable β ha k a hr).read V * T.read V * (insertionTable β ha k a hr).read V =
      ∑ i, ∑ j, (factorTable β ha k a hr T i j).read V *
        (referenceTable β ha k).read V * (maskTable ha k a j).read V := by
  apply operator_sandwich_sum
  filter_upwards [fit hV P k] with p hp
  have hP : low P k p ⊆ Patch.total p := (low_bits hp.1).trans hp.2
  have hA : low A k p ⊆ Patch.total p := (Equator.Plane.block_mono le_rfl (ha p.1)).trans hP
  have hb (B : Table (low P k)) : B.family.val p = Wave.onRegion hP (B.matrix p) :=
    B.family_apply hP
  simp only [hb,T.family_apply hA]
  exact onRegion_insertion_sandwich (XY.freeState (β p.1)) (ha p.1) hP (a p.1) r (T.matrix p)

theorem sandwich_local {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hV : (V : Filter Index) ≤ mesh U) {r : ℝ} (hr : 0 < r) (T : Table (low A k))
    {S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {M : VonNeumannAlgebra H}
    {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}
    (hRef : Local S M Y ((referenceTable β ha k).read V))
    (hFactor : ∀ i j, Reduces S M ((factorTable β ha k a hr T i j).read V))
    (hMask : ∀ j, Reduces S M ((maskTable ha k a j).read V))
    (hComm : ∀ j, Commute ((maskTable ha k a j).read V) Y) :
    Local S M Y ((insertionTable β ha k a hr).read V * T.read V *
      (insertionTable β ha k a hr).read V) := by
  rw [sandwich β ha k a hV hr T]
  exact Local.sum Finset.univ fun i _ => Local.sum Finset.univ fun j _ =>
    hRef.sandwich (hFactor i j) (hMask j) (hComm j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows
end
