module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Insertion.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Cut

/-! The true finite-region sandwich lifts to the completed ultraproduct.
Its factors are uniformly bounded tables on the same outer patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows

open Filter Matrix MeasureTheory UniqueCFT.Entropy Loop.Time.Light
open Plane.Bridge (Config)
open scoped Matrix.Norms.L2Operator

variable (ν : ProbabilityMeasure Config) {A P : Sites} (ha : ∀ i, A i ⊆ P i) (k : ℕ → ℕ)
  {I : Type} [DecidableEq I] (a : ∀ i, Entry.Head (A i) (P i) (k i) → I)

private theorem norm_insertionMask_le_one (i : ℕ) (j : I)
    (w : UniqueCFT.Entropy.Pattern (Plane.block (k i) (P i))) :
    ‖insertionMask (ha i) (k i) (a i) j w‖ ≤ 1 := by
  rw [insertionMask_apply]
  split_ifs <;> simp

def referenceTable : Table (low P k) where
  matrix p := referenceAt ν (ha p.1) (k p.1)
  bounded := ⟨1,fun p => referenceAt_norm ν (ha p.1) (k p.1)⟩

def maskTable (j : I) : Table (low P k) where
  matrix p := diagonal (insertionMask (ha p.1) (k p.1) (a p.1) j)
  bounded := ⟨1,fun p => by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (norm_insertionMask_le_one ha k a p.1 j)⟩

def factorTable {r : ℝ} (hr : 0 < r) (T : Table (low A k)) (i j : I) : Table (low P k) where
  matrix p := diagonal (insertionFactor ν (ha p.1) (k p.1) (a p.1) r (T.matrix p) i j)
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
    exact (norm_insertionCoefficient_le ν (k p.1) (a p.1) hr (T.matrix p) _ i j).trans
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hC p) hr.le) hr.le)

variable [Fintype I]

def insertionTable {r : ℝ} (hr : 0 < r) : Table (low P k) where
  matrix p := insertion ν (ha p.1) (k p.1) (a p.1) r
  bounded := ⟨1,fun p => insertion_norm ν (ha p.1) (k p.1) (a p.1) hr⟩

private theorem operator_sandwich_sum {ι J : Type*} [Fintype J]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (V : Ultrafilter ι) (P X R : Ultra.operators E)
    (L : J → J → Ultra.operators E) (M : J → Ultra.operators E)
    (h : ∀ᶠ p in V, P.val p * X.val p * P.val p =
      ∑ i, ∑ j, (L i j).val p * R.val p * (M j).val p) :
    Ultra.operator V P * Ultra.operator V X * Ultra.operator V P =
      ∑ i, ∑ j, Ultra.operator V (L i j) * Ultra.operator V R * Ultra.operator V (M j) := by
  apply Ultra.operator_ext
  intro x
  have hprod (B C D : Ultra.operators E) :
      (Ultra.operator V B * Ultra.operator V C * Ultra.operator V D) (Ultra.vector V x) =
        Ultra.vector V (Ultra.act B (Ultra.act C (Ultra.act D x))) := by
    simp only [mul_apply_eq_comp,Ultra.operator_vector]
  rw [hprod]
  simp_rw [_root_.sum_apply,hprod,← map_sum]
  apply Ultra.vector_eq
  filter_upwards [h] with p hp
  let ev : Ultra.sections E →ₗ[ℂ] E p :=
    (LinearMap.proj p).comp (Ultra.sections E).subtype
  change (Ultra.act P (Ultra.act X (Ultra.act P x))).val p =
    ev (∑ i, ∑ j, Ultra.act (L i j) (Ultra.act R (Ultra.act (M j) x)))
  simp only [map_sum,ev,LinearMap.comp_apply,LinearMap.proj_apply,Submodule.subtype_apply,
    Ultra.act_apply]
  simpa only [_root_.sum_apply,mul_apply_eq_comp] using
    congrArg (fun B : E p →L[ℂ] E p => B (x.val p)) hp

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}

theorem sandwich (hV : (V : Filter Index) ≤ mesh U) {r : ℝ} (hr : 0 < r)
    (T : Table (low A k)) :
    (insertionTable ν ha k a hr).read V * T.read V * (insertionTable ν ha k a hr).read V =
      ∑ i, ∑ j, (factorTable ν ha k a hr T i j).read V *
        (referenceTable ν ha k).read V * (maskTable ha k a j).read V := by
  apply operator_sandwich_sum
  filter_upwards [fit hV P k] with p hp
  have hP : low P k p ⊆ Patch.total p := (low_bits hp.1).trans hp.2
  have hA : low A k p ⊆ Patch.total p := (Plane.block_mono le_rfl (ha p.1)).trans hP
  have hb (B : Table (low P k)) : B.family.val p = Wave.onRegion hP (B.matrix p) :=
    B.family_apply hP
  simp only [hb,T.family_apply hA]
  exact onRegion_insertion_sandwich ν (ha p.1) hP (a p.1) r (T.matrix p)

theorem sandwich_local {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hV : (V : Filter Index) ≤ mesh U) {r : ℝ} (hr : 0 < r) (T : Table (low A k))
    {S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {M : VonNeumannAlgebra H}
    {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}
    (hRef : Local S M Y ((referenceTable ν ha k).read V))
    (hFactor : ∀ i j, Reduces S M ((factorTable ν ha k a hr T i j).read V))
    (hMask : ∀ j, Reduces S M ((maskTable ha k a j).read V))
    (hComm : ∀ j, Commute ((maskTable ha k a j).read V) Y) :
    Local S M Y ((insertionTable ν ha k a hr).read V * T.read V *
      (insertionTable ν ha k a hr).read V) := by
  rw [sandwich ν ha k a hV hr T]
  exact Local.sum Finset.univ fun i _ => Local.sum Finset.univ fun j _ =>
    hRef.sandwich (hFactor i j) (hMask j) (hComm j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows
end
