module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region

/-! Tensor products on disjoint finite digit sets act as the two
successive matrix actions on every containing wave box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.MatrixAction

open Finset Matrix UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge (Row)
open scoped Kronecker

variable {s t : Finset Bit}

def join (hd : Disjoint s t) (M : Matrix (Row s) (Row s) ℂ) (N : Matrix (Row t) (Row t) ℂ) :
    Matrix (Row (s ∪ t)) (Row (s ∪ t)) ℂ :=
  (M ⊗ₖ N).submatrix (split hd rfl) (split hd rfl)

theorem join_apply (hd : Disjoint s t) (M : Matrix (Row s) (Row s) ℂ) (N : Matrix (Row t) (Row t) ℂ)
    (a b : Row (s ∪ t)) :
    join hd M N a b =
      M (Wave.restrictBits subset_union_left a) (Wave.restrictBits subset_union_left b) *
        N (Wave.restrictBits subset_union_right a) (Wave.restrictBits subset_union_right b) :=
  rfl

private theorem rest_full {u : Finset Bit} (a b : Row u) : Wave.rest u a = Wave.rest u b := by
  funext i
  exact ((mem_sdiff.mp i.property).2 (mem_sdiff.mp i.property).1).elim

private theorem left_rest_eq (hd : Disjoint s t) (a b : Row (s ∪ t)) :
    Wave.rest s a = Wave.rest s b ↔
      Wave.restrictBits subset_union_right a = Wave.restrictBits subset_union_right b :=
  (Wave.rest_iff hd subset_union_right rfl a b).trans (and_iff_left (rest_full a b))

private theorem right_rest_eq (hd : Disjoint s t) (a b : Row (s ∪ t)) :
    Wave.rest t a = Wave.rest t b ↔
      Wave.restrictBits subset_union_left a = Wave.restrictBits subset_union_left b :=
  (Wave.rest_iff hd.symm subset_union_left (union_comm t s) a b).trans
    (and_iff_left (rest_full a b))

private theorem join_left (hd : Disjoint s t) (M : Matrix (Row s) (Row s) ℂ) :
    Wave.onRegion (subset_union_left : s ⊆ s ∪ t) M =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (join hd M (1 : Matrix (Row t) (Row t) ℂ)) := by
  rw [Wave.onRegion]
  congr 1
  ext a b
  simp only [Matrix.of_apply,join_apply,Matrix.one_apply,left_rest_eq hd]

private theorem join_right (hd : Disjoint s t) (N : Matrix (Row t) (Row t) ℂ) :
    Wave.onRegion (subset_union_right : t ⊆ s ∪ t) N =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (join hd (1 : Matrix (Row s) (Row s) ℂ) N) := by
  rw [Wave.onRegion]
  congr 1
  ext a b
  simp only [Matrix.of_apply,join_apply,Matrix.one_apply,right_rest_eq hd]
  exact mul_comm _ _

theorem join_mul (hd : Disjoint s t) (M : Matrix (Row s) (Row s) ℂ) (N : Matrix (Row t) (Row t) ℂ) :
    join hd M 1 * join hd 1 N = join hd M N := by
  rw [join,join,join,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul]

theorem wave_join (hd : Disjoint s t) {p : Index} (h : s ∪ t ⊆ Patch.total p)
    (M : Matrix (Row s) (Row s) ℂ) (N : Matrix (Row t) (Row t) ℂ) :
    Edge.Coarse.act (s ∪ t) (join hd M N) p =
      Edge.Coarse.act s M p * Edge.Coarse.act t N p := by
  rw [Edge.Coarse.act_of_subset _ h,Edge.Coarse.act_of_subset _ (subset_union_left.trans h),
    Edge.Coarse.act_of_subset _ (subset_union_right.trans h)]
  have hl : Wave.onRegion (subset_union_left.trans h) M = Wave.onRegion h (join hd M 1) := by
    rw [← Edge.onRegion_trans subset_union_left h M,join_left hd,
      StarAlgEquiv.symm_apply_apply]
  have hr : Wave.onRegion (subset_union_right.trans h) N = Wave.onRegion h (join hd 1 N) := by
    rw [← Edge.onRegion_trans subset_union_right h N,join_right hd,
      StarAlgEquiv.symm_apply_apply]
  rw [hl,hr,← Edge.regionHom_apply h (join hd M N),← Edge.regionHom_apply h (join hd M 1),
    ← Edge.regionHom_apply h (join hd 1 N),← map_mul,join_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.MatrixAction
end
