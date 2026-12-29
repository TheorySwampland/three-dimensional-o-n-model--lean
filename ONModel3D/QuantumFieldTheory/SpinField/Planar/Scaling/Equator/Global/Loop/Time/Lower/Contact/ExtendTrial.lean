module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.InnerWindow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Patch
import UniqueCFT.Entropy.MatrixRecordRestriction
import UniqueCFT.Entropy.MatrixTraceRestriction
import UniqueCFT.Entropy.PlaneRestriction
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Tensoring an interior operator with the identity preserves the
three entries of its trial in the enclosing finite patches. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set Matrix UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Kosaki
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
open scoped Kronecker Matrix.Norms.L2Operator

private theorem matrixSet_restrict {A B S T K L : Type*} [Fintype A] [Fintype B]
    [Fintype S] [Fintype T] [Fintype K] [Fintype L] [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq T]
    [DecidableEq K] [DecidableEq L]
    (e : A ≃ S × K) (f : B ≃ T × L) (ρ : Matrix (A × B) (A × B) ℝ) :
    let σ := Mutual.restrictBoth e f ρ
    matrixSet σ ⊆ matrixSet ρ ∧ ∀ t : ℝ, ∀ X : Matrix (S × T) (S × T) ℝ,
      ∃ Y : Matrix (A × B) (A × B) ℝ, ‖Y‖ ≤ ‖X‖ ∧
        objective σ (Mutual.product σ) t X = objective ρ (Mutual.product ρ) t Y := by
  classical
  let g := Mutual.regroup e f
  let F (X : Matrix (S × T) (S × T) ℝ) := reindex g.symm g.symm (X ⊗ₖ (1 : Matrix (K × L) (K × L) ℝ))
  have htrace (D : Matrix (A × B) (A × B) ℝ) (X : Matrix (S × T) (S × T) ℝ) :
      (D * F X).trace = (Mutual.restrictBoth e f D * X).trace := by
    dsimp only [F]
    rw [← Mutual.trace_reindex_mul,Mutual.restrictBoth,trace_mul_kronecker_one]
  have hmul (X Y : Matrix (S × T) (S × T) ℝ) : F X * F Y = F (X*Y) := by
    simp only [F,reindex_apply,Equiv.symm_symm,submatrix_mul_equiv]
    rw [← mul_kronecker_mul,Matrix.one_mul]
  have ht (X : Matrix (S × T) (S × T) ℝ) : (F X)ᵀ = F Xᵀ := by
    simp only [F,transpose_reindex, ← kroneckerMap_transpose,transpose_one]
  dsimp only
  constructor
  · rintro _ ⟨Y,Z,rfl⟩
    refine ⟨F Y,F Z,?_⟩
    simp only [domainSquare,rangeSquare,domainPair,rangePair,ht,hmul,htrace,Mutual.product_restrictBoth]
  intro t X
  refine ⟨F X,Mutual.norm_lift_le g X,?_⟩
  simp only [objective,ht,hmul,htrace,Mutual.product_restrictBoth]

private theorem matrixSet_patch {A B P Q : Light.Patch} {i n k : ℕ}
    (hA : A i n ⊆ P i n) (hB : B i n ⊆ Q i n) (hd : Disjoint (P i n) (Q i n))
    (hf : P i n ∪ Q i n ⊆ Plane.layer n) :
    let σ := Light.Patch.joint A B (i,n,k)
    let ρ := Light.Patch.joint P Q (i,n,k)
    matrixSet σ ⊆ matrixSet ρ ∧ ∀ t : ℝ, ∀ X,
      ∃ Y, ‖Y‖ ≤ ‖X‖ ∧ objective σ (Mutual.product σ) t X = objective ρ (Mutual.product ρ) t Y := by
  dsimp only
  let p := (i,n,k)
  have hQ : Light.Patch.remove A B i n ⊆ Light.Patch.remove P Q i n := by
    intro j hj
    have hj' := hB (Finset.mem_sdiff.mp hj).1
    exact Finset.mem_sdiff.mpr ⟨hj',fun h => Finset.disjoint_left.mp hd h hj'⟩
  have hu := Plane.block_mono (k := k) le_rfl hA
  have hv := Plane.block_mono (k := k) le_rfl hQ
  have h := Mutual.restrictBoth_finiteJoint (Plane.data (Plane.sample n))
    (Light.Patch.disjoint_bits P Q p) hu hv (Light.Patch.fits P Q hf)
  change Mutual.restrictBoth (Mutual.subsetSplit hu) (Mutual.subsetSplit hv)
    (Light.Patch.joint P Q p) = Light.Patch.joint A B p at h
  rw [← h]
  exact matrixSet_restrict _ _ _

open UniqueCFT.Entropy.PulseWord.Algebra

/-- A strong implementation on smaller finite patches extends to the
larger patches in the same digit state. -/
theorem strong_extend {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {X Y : VonNeumannAlgebra H} {V : Filter Light.Index} {A B P Q : Light.Patch}
    (h : Light.Strong V (Light.Patch.joint A B) Ω X Y)
    (hf : ∀ᶠ u in V, A u.1 u.2.1 ⊆ P u.1 u.2.1 ∧ B u.1 u.2.1 ⊆ Q u.1 u.2.1 ∧
      Disjoint (P u.1 u.2.1) (Q u.1 u.2.1) ∧ P u.1 u.2.1 ∪ Q u.1 u.2.1 ⊆ Plane.layer u.2.1) :
    Light.Strong V (Light.Patch.joint P Q) Ω X Y := by
  intro x hx ε hε
  filter_upwards [h x hx ε hε,hf] with u hu hh
  obtain ⟨y,hy,hd⟩ := hu
  exact ⟨y,(matrixSet_patch hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).1 hy,hd⟩

/-- Restricting the lattice patches preserves the bounded outer tests. -/
theorem test_restrict {V : Filter Light.Index} {A B P Q : Light.Patch} {G : ℝ → ℝ}
    (h : Test V (Light.Patch.joint P Q) G)
    (hf : ∀ᶠ u in V, A u.1 u.2.1 ⊆ P u.1 u.2.1 ∧ B u.1 u.2.1 ⊆ Q u.1 u.2.1 ∧
      Disjoint (P u.1 u.2.1) (Q u.1 u.2.1) ∧ P u.1 u.2.1 ∪ Q u.1 u.2.1 ⊆ Plane.layer u.2.1) :
    Test V (Light.Patch.joint A B) G := by
  intro t ht K hK ε hε
  filter_upwards [h t ht K hK ε hε,hf] with i hi hh
  intro X hX
  obtain ⟨Y,hY,he⟩ := (matrixSet_patch hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).2 t X
  exact he.le.trans (hi Y (hY.trans hX))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
