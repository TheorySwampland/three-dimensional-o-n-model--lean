module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Comparison
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.ExtendTrial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Patch
import UniqueCFT.Entropy.MatrixRecordRestriction
import UniqueCFT.Entropy.MatrixTraceRestriction
import UniqueCFT.Entropy.PlaneRestriction
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Extend inner matrix trials and restrict outer comparisons without
changing the row or its cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Patch

open Filter Set Matrix UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Kosaki
open Equator.Loop.Time
open Equator.Contact.Outer
open scoped Kronecker Matrix.Norms.L2Operator

variable {b : ℕ → Length.Band}

private theorem matrixSet_patch {A B P Q : Light.Patch} {i n k : ℕ}
    (hA : A i n ⊆ P i n) (hB : B i n ⊆ Q i n) (hd : Disjoint (P i n) (Q i n))
    (hf : P i n ∪ Q i n ⊆ Equator.Plane.layer n) :
    let σ := joint b A B (i,n,k)
    let ρ := joint b P Q (i,n,k)
    matrixSet σ ⊆ matrixSet ρ ∧ ∀ t : ℝ, ∀ X,
      ∃ Y, ‖Y‖ ≤ ‖X‖ ∧ objective σ (Mutual.product σ) t X = objective ρ (Mutual.product ρ) t Y := by
  dsimp only
  let p := (i,n,k)
  have hQ : Light.Patch.remove A B i n ⊆ Light.Patch.remove P Q i n := by
    intro j hj
    have hj' := hB (Finset.mem_sdiff.mp hj).1
    exact Finset.mem_sdiff.mpr ⟨hj',fun h => Finset.disjoint_left.mp hd h hj'⟩
  have hu := Equator.Plane.block_mono (k := k) le_rfl hA
  have hv := Equator.Plane.block_mono (k := k) le_rfl hQ
  have h := Mutual.restrictBoth_finiteJoint (Equator.Plane.data (sample (b i) n))
    (Light.Patch.disjoint_bits P Q p) hu hv (Light.Patch.fits P Q hf)
  change Mutual.restrictBoth (Mutual.subsetSplit hu) (Mutual.subsetSplit hv)
    (joint b P Q p) = joint b A B p at h
  rw [← h]
  exact Lower.Contact.matrixSet_restrict _ _ _

open UniqueCFT.Entropy.PulseWord.Algebra

/-- A strong implementation on smaller finite patches extends to the
larger patches in the same digit state. -/
theorem strong_extend {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {X Y : VonNeumannAlgebra H} {V : Filter Light.Index} {A B P Q : Light.Patch}
    (h : Light.Strong V (joint b A B) Ω X Y)
    (hf : ∀ᶠ u in V, A u.1 u.2.1 ⊆ P u.1 u.2.1 ∧ B u.1 u.2.1 ⊆ Q u.1 u.2.1 ∧
      Disjoint (P u.1 u.2.1) (Q u.1 u.2.1) ∧ P u.1 u.2.1 ∪ Q u.1 u.2.1 ⊆ Equator.Plane.layer u.2.1) :
    Light.Strong V (joint b P Q) Ω X Y := by
  intro x hx ε hε
  filter_upwards [h x hx ε hε,hf] with u hu hh
  obtain ⟨y,hy,hd⟩ := hu
  exact ⟨y,(matrixSet_patch (b := b) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).1 hy,hd⟩

/-- Restricting the lattice patches preserves the bounded outer tests. -/
theorem test_restrict {V : Filter Light.Index} {A B P Q : Light.Patch} {G : ℝ → ℝ}
    (h : Test V (joint b P Q) G)
    (hf : ∀ᶠ u in V, A u.1 u.2.1 ⊆ P u.1 u.2.1 ∧ B u.1 u.2.1 ⊆ Q u.1 u.2.1 ∧
      Disjoint (P u.1 u.2.1) (Q u.1 u.2.1) ∧ P u.1 u.2.1 ∪ Q u.1 u.2.1 ⊆ Equator.Plane.layer u.2.1) :
    Test V (joint b A B) G := by
  intro t ht K hK ε hε
  filter_upwards [h t ht K hK ε hε,hf] with i hi hh
  intro X hX
  obtain ⟨Y,hY,he⟩ := (matrixSet_patch (b := b) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).2 t X
  exact he.le.trans (hi Y (hY.trans hX))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Patch
end
