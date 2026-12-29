module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Insertion.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region

/-! The regularized insertion decomposes a true local test into the
reference matrix and diagonal label readings, also in full-layer coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open MeasureTheory Matrix UniqueCFT.Entropy Loop.Time.Light
open Plane (block Bit)
open Plane.Bridge (Config)
open Entry (head Head Rim)
open scoped Matrix.Norms.L2Operator Kronecker

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable {A P : Finset Sweep.Site} {D : Finset Bit}

def expandAt (ha : A ⊆ P) (k : ℕ) (T : Matrix (Pattern (block k A)) (Pattern (block k A)) ℂ) :
    Matrix (Pattern (block k P)) (Pattern (block k P)) ℂ :=
  let e := (Mutual.subsetSplit (Plane.block_mono (le_refl k) ha)).symm
  Matrix.reindex e e (T ⊗ₖ (1 : Matrix (Rim A P k) (Rim A P k) ℂ))

theorem onRegion_expandAt (ha : A ⊆ P) {k : ℕ} (hp : block k P ⊆ D)
    (T : Matrix (Pattern (block k A)) (Pattern (block k A)) ℂ) :
    Wave.onRegion hp (expandAt ha k T) =
      Wave.onRegion ((Plane.block_mono (le_refl k) ha).trans hp) T := by
  let hs := Plane.block_mono (le_refl k) ha
  have he : expandAt ha k T =
      (toEuclideanCLM (𝕜 := ℂ) (n := Pattern (block k P))).symm (Wave.onRegion hs T) := by
    rw [expandAt,Wave.onRegion,StarAlgEquiv.symm_apply_apply]
    ext p q
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,Matrix.of_apply]
    rfl
  rw [he,Edge.onRegion_trans]

variable (ν : ProbabilityMeasure Config) {I : Type} [DecidableEq I]

def insertionCoefficient (k : ℕ) (a : Head A P k → I) (r : ℝ)
    (T : Matrix (Pattern (block k A)) (Pattern (block k A)) ℂ) (u : Rim A P k) (i j : I) : ℂ :=
  clampCoefficient (Clamp.kernel ν.toMeasure (head A P k)) a r (fun _ => T) u i j

theorem norm_insertionCoefficient_le (k : ℕ) (a : Head A P k → I) {r : ℝ} (hr : 0 < r)
    (T : Matrix (Pattern (block k A)) (Pattern (block k A)) ℂ) (u : Rim A P k) (i j : I) :
    ‖insertionCoefficient ν k a r T u i j‖ ≤ ‖T‖ / r / r :=
  norm_clampCoefficient_le (kernel_head_nonneg ν k) (kernel_head_total ν k) a hr
    (fun _ => le_rfl) u i j

def insertionMask (ha : A ⊆ P) (k : ℕ) (a : Head A P k → I) (i : I)
    (w : Pattern (block k P)) : ℂ :=
  (Redraw.flag i (a (Mutual.subsetSplit (Plane.block_mono (le_refl k) ha) w)) : ℂ)

theorem insertionMask_apply (ha : A ⊆ P) (k : ℕ) (a : Head A P k → I) (i : I)
    (w : Pattern (block k P)) :
    insertionMask ha k a i w =
      if a (Mutual.subsetSplit (Plane.block_mono (le_refl k) ha) w) = i then 1 else 0 := by
  unfold insertionMask Redraw.flag
  split_ifs <;> simp

def insertionFactor (ha : A ⊆ P) (k : ℕ) (a : Head A P k → I) (r : ℝ)
    (T : Matrix (Pattern (block k A)) (Pattern (block k A)) ℂ) (i j : I)
    (w : Pattern (block k P)) : ℂ :=
  insertionCoefficient ν k a r T ((Mutual.subsetSplit (Plane.block_mono (le_refl k) ha) w).2) i j *
    insertionMask ha k a i w

variable [Fintype I]

set_option maxHeartbeats 500000 in
theorem insertion_sandwich (ha : A ⊆ P) (k : ℕ) (a : Head A P k → I) (r : ℝ)
    (T : Matrix (Pattern (block k A)) (Pattern (block k A)) ℂ) :
    insertion ν ha k a r * expandAt ha k T * insertion ν ha k a r =
      ∑ i, ∑ j, diagonal (insertionFactor ν ha k a r T i j) *
        referenceAt ν ha k * diagonal (insertionMask ha k a j) := by
  let e := Mutual.subsetSplit (Plane.block_mono (le_refl k) ha)
  let R := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  let m := Clamp.kernel ν.toMeasure (head A P k)
  have hT : controlled (fun _ : Rim A P k => T) =
      T ⊗ₖ (1 : Matrix (Rim A P k) (Rim A P k) ℂ) := by
    ext ⟨x,u⟩ ⟨y,v⟩
    simp only [controlled_apply,Matrix.kronecker_apply,Matrix.one_apply]
    split_ifs <;> simp
  have hdiag (f : Head A P k → ℂ) : R (diagonal f) = diagonal (f ∘ e) :=
    submatrix_diagonal_equiv f e
  let g (i j : I) (w : Head A P k) :=
    clampCoefficient m a r (fun _ => T) w.2 i j * (if a w = i then 1 else 0)
  let f (j : I) (w : Head A P k) : ℂ := if a w = j then 1 else 0
  have hg (i j : I) : R (diagonal (g i j)) = diagonal (insertionFactor ν ha k a r T i j) := by
    rw [hdiag]
    congr 1
    funext w
    rw [insertionFactor,insertionMask_apply]
    rfl
  have hf (j : I) : R (diagonal (f j)) = diagonal (insertionMask ha k a j) := by
    rw [hdiag]
    congr 1
    funext w
    rw [insertionMask_apply]
    rfl
  have hR : R (controlledReference m) = referenceAt ν ha k := rfl
  let C := controlledClamp m a r
  calc
    _ = R (C * controlled (fun _ : Rim A P k => T) * C) := by
      rw [map_mul,map_mul,hT]
      rfl
    _ = R (∑ i, ∑ j, diagonal (g i j) * controlledReference m * diagonal (f j)) :=
      congrArg R (controlled_sandwich m a r (fun _ => T))
    _ = _ := by simp only [map_sum,map_mul,hg,hR,hf]

theorem onRegion_insertion_sandwich (ha : A ⊆ P) {k : ℕ} (hp : block k P ⊆ D)
    (a : Head A P k → I) (r : ℝ)
    (T : Matrix (Pattern (block k A)) (Pattern (block k A)) ℂ) :
    Wave.onRegion hp (insertion ν ha k a r) *
        Wave.onRegion ((Plane.block_mono (le_refl k) ha).trans hp) T *
        Wave.onRegion hp (insertion ν ha k a r) =
      ∑ i, ∑ j, Wave.onRegion hp (diagonal (insertionFactor ν ha k a r T i j)) *
        Wave.onRegion hp (referenceAt ν ha k) * Wave.onRegion hp (diagonal (insertionMask ha k a j)) := by
  have h := congrArg (Edge.regionHom hp) (insertion_sandwich ν ha k a r T)
  simpa only [map_mul,map_sum,Edge.regionHom_apply,onRegion_expandAt] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
