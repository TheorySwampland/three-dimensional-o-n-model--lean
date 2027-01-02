module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.First
import Mathlib.Tactic.Abel

/-! The core equation uses the shell after the marked sphere. The vacuum equation reads the current shell. Both carry their own remaining lengths. -/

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


def bridge (j : ℕ) : Matrix κ κ J :=
  Matrix.of fun i k => crest F b L G (resize F.ratio g) (b.front J g k) j i

def feedback (j : ℕ) : Matrix κ κ J :=
  bridge F b L G g j * G g

def hollow (j : ℕ) : Matrix κ (Fin 1) J :=
  Matrix.of fun i _ => crest F b L G g 1 j i

def tail (T : ℕ) (i : κ) : J :=
  ∑ j ∈ range T, masked F b L G U (resize F.ratio g) (b.front J g i) j

def bare (T : ℕ) : J :=
  ∑ j ∈ range T, masked F b L G U g 1 j

theorem unit (T : ℕ) :
    row F b U g T = tail F b L G U g T +
      ∑ j ∈ range T, current F b G U (sphere F.ratio g (j+1)) (T-(j+1)) ᵥ*
        bridge F b L G g j := by
  funext i
  rw [row,decompose F b L G,sum_add_distrib]
  simp only [Pi.add_apply,tail,Finset.sum_apply,shift]
  rfl

theorem top (T : ℕ) :
    current F b G U g T - ∑ j ∈ range T,
      current F b G U (sphere F.ratio g (j+1)) (T-(j+1)) ᵥ* feedback F b L G g j =
        tail F b L G U g T ᵥ* G g := by
  rw [current,unit F b L G,Matrix.add_vecMul]
  refine sub_eq_iff_eq_add.mpr (congrArg (_ + ·) ?_)
  simp only [feedback,← Matrix.vecMul_vecMul]
  funext i
  simp only [Matrix.vecMul,dotProduct,Finset.sum_apply,Finset.sum_mul]
  rw [sum_comm]

theorem bottom (T : ℕ) (h : total F U g T 1 = 0) :
    ∑ j ∈ range T, current F b G U (sphere F.ratio g j) (T-(j+1)) ᵥ* hollow F b L G g j =
      fun _ => -bare F b L G U g T := by
  rw [decompose F b L G,sum_add_distrib] at h
  funext i
  rw [Finset.sum_apply]
  exact eq_neg_of_add_eq_zero_right h

theorem centered (T : ℕ) (h : total F U g T 1 = 0) (a : J) :
    total F U g T X =
      (∑ j ∈ range T, (masked F b L G U g X j - a * masked F b L G U g 1 j)) +
      ∑ j ∈ range T, current F b G U (sphere F.ratio g j) (T-(j+1)) ⬝ᵥ
        (crest F b L G g X j - a • crest F b L G g 1 j) := by
  rw [decompose F b L G,sum_add_distrib] at h
  rw [decompose F b L G,sum_add_distrib]
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,sum_sub_distrib,← Finset.mul_sum]
  rw [sub_add_sub_comm,← mul_add,h,mul_zero,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
