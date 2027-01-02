module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Estimate
import Mathlib.Tactic.Abel

/-! Keep the reference inverse on the right throughout the first cut. This compares the coefficients on the short rows and pays the omitted shells only against the desired kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Finset Filter Network Network.Flow WordJet
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Real (exp log)
open scoped Classical Matrix Topology


variable {κ : Type} [Fintype κ]


variable (F : Frame κ) (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (G : Sphere → Matrix κ κ Direction) (U : Sphere → Space Direction →ₗ[Direction] Direction)
    (g : Sphere) (T : ℕ) (D : Matrix κ κ Direction)

theorem pushed :
    row F b U g T ᵥ* D = tail F b L G U g T ᵥ* D +
      ∑ j ∈ range T, current F b G U (sphere F.ratio g (j+1)) (T-(j+1)) ᵥ*
        (bridge F b L G g j * D) := by
  rw [unit F b L G,Matrix.add_vecMul]
  refine congrArg (_ + ·) ?_
  simp only [← Matrix.vecMul_vecMul]
  funext i
  simp only [Matrix.vecMul,dotProduct,Finset.sum_apply,Finset.sum_mul]
  rw [sum_comm]

theorem first_row (A : ℕ → Matrix κ κ Direction) :
    current F b G U g T - (∑ j ∈ range T,
      current F b G U (sphere F.ratio g (j+1)) T ᵥ* (A j * D)) - tail F b L G U g T ᵥ* D =
    (row F b U g T ᵥ* (G g - D) + ∑ j ∈ range T,
      current F b G U (sphere F.ratio g (j+1)) (T-(j+1)) ᵥ*
        ((bridge F b L G g j - A j) * D)) -
      ∑ j ∈ range T, lost F b G U (sphere F.ratio g (j+1)) T j ᵥ* (A j * D) := by
  simp only [lost,Matrix.vecMul_sub,sub_mul,Matrix.sub_vecMul,sum_sub_distrib]
  rw [pushed F b L G U g T D,current]
  abel

theorem last_row (B : ℕ → Matrix κ (Fin 1) Direction) (h : total F U g T 1 = 0) :
    (∑ j ∈ range T, current F b G U (sphere F.ratio g j) T ᵥ* B j) -
        (fun _ : Fin 1 => -bare F b L G U g T) =
    (∑ j ∈ range T, lost F b G U (sphere F.ratio g j) T j ᵥ* B j) -
      ∑ j ∈ range T, current F b G U (sphere F.ratio g j) (T-(j+1)) ᵥ*
        (hollow F b L G g j - B j) := by
  rw [← bottom F b L G U g T h]
  simp only [lost,Matrix.vecMul_sub,Matrix.sub_vecMul,sum_sub_distrib]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
