module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Clock
import Mathlib.Tactic.Abel

/-! The omitted part of a finite outer row is supported in the terminal interval. After centering, the unchanged word and the empty word use the same terminal interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (erase packet)
open Touch (through rear)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ) [Fintype κ] (b : Book κ)
    (L : Space J →ₗ[J] J) (G : Sphere → Matrix κ κ J)
    (U : Sphere → Space J →ₗ[J] J) (g : Sphere) (X : Space J)


def shell (n : ℕ) (i : κ) : J :=
  U (sphere F.ratio g (n+1)) (b.front J g i)

theorem current_sum (T : ℕ) :
    current F b G U g T = ∑ n ∈ range T, shell F b U g n ᵥ* G g := by
  funext i
  simp only [current,row,total,LinearMap.sum_apply,shift,Matrix.vecMul,dotProduct,
    Finset.sum_apply,Finset.sum_mul,shell]
  rw [sum_comm]

theorem lost_sum (T j : ℕ) :
    lost F b G U g T j = ∑ n ∈ Ico (T-(j+1)) T, shell F b U g n ᵥ* G g := by
  rw [lost,current_sum,current_sum,sum_Ico_eq_sub _ (Nat.sub_le _ _)]

def swing (a : J) (j : ℕ) : κ → J :=
  crest F b L G g X j - a • crest F b L G g 1 j

theorem fixed (T : ℕ) (h : total F U g T 1 = 0) (a : J) :
    total F U g T X =
      (∑ j ∈ range T, (masked F b L G U g X j - a * masked F b L G U g 1 j)) +
      (∑ j ∈ range T, clock F b G U g T ((F.long*j:ℕ):ℤ) ⬝ᵥ swing F b L G g X a j) -
      ∑ j ∈ range T, lost F b G U (sphere F.ratio g j) T j ⬝ᵥ swing F b L G g X a j := by
  rw [centered F b L G U g X T h a]
  simp only [stamp,lost,swing,sub_dotProduct,sum_sub_distrib]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
