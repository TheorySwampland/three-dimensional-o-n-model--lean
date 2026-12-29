module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Close.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Weighted.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Angular

/-! Reindexing the paired table and recovering its real panel norm. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Matrix
open Recovery.Plane.Balance (reflected)
open Recovery.Plane.Balance.Heat
open scoped Kronecker Matrix.Norms.L2Operator

/-- Relabel the two occurrences of the paired index by the same equivalence. -/
theorem paired_reindex {J S T : Type*} [Fintype J] [Fintype S] [Fintype T]
    (E : S ≃ T) (M : S → Matrix J J ℂ) (W : Matrix T T ℝ) :
    paired (W.submatrix E E) M = paired W (fun t => M (E.symm t)) := by
  let f (a b : T) :=
    (W a b : ℂ) • (M (E.symm a) ⊗ₖ (M (E.symm b)).map (starRingEnd ℂ))
  calc
    _ = ∑ a : S, ∑ b : S, f (E a) (E b) := by
      simp only [paired,f,Matrix.submatrix_apply,Equiv.symm_apply_apply]
    _ = ∑ a : S, ∑ b : T, f (E a) b :=
      Finset.sum_congr rfl fun a _ => E.sum_comp (f (E a))
    _ = _ := E.sum_comp (fun a => ∑ b : T, f a b)

private theorem paired_real {J S : Type*} [Fintype J] [Fintype S]
    (W : Matrix S S ℝ) (N : S → Matrix J J ℝ) :
    paired W (fun s => (N s).map Complex.ofReal) =
      (∑ a, ∑ b, W a b • (N a ⊗ₖ N b)).map Complex.ofReal := by
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  simp only [paired, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kronecker_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.conj_ofReal]

/-- The square norm of the unloaded pairing is the square norm of the real panel. -/
theorem paired_norm {I J K P R : Type}
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype K] [Fintype P] [Fintype R]
    (A : I × K → Matrix J J ℝ) (cap : R → Matrix J J ℝ)
    (link : Matrix (J × J) (J × J) ℝ) (b k : ℕ) (e : P ≃ (Fin b → I)) (w : Matrix P P ℝ)
    [DecidableEq (Idle I K R b k)] (hcap : reflected cap = link) :
    let W := w ⊗ₖ (1 : Matrix (Idle I K R b k) (Idle I K R b k) ℝ)
    let N (z : P × Idle I K R b k) := (half A cap b k e z).map Complex.ofReal
    let V := panel A link b k e w
    ‖paired W N * (paired W N)ᴴ‖ = ‖V * Vᵀ‖ := by
  let W := w ⊗ₖ (1 : Matrix (Idle I K R b k) (Idle I K R b k) ℝ)
  let N (z : P × Idle I K R b k) := (half A cap b k e z).map Complex.ofReal
  let V := panel A link b k e w
  change ‖paired W N * (paired W N)ᴴ‖ = ‖V * Vᵀ‖
  have hp : paired W N = V.map Complex.ofReal :=
    (paired_real W (half A cap b k e)).trans
      (congrArg (fun M : Matrix (J × J) (J × J) ℝ => M.map Complex.ofReal)
        (close_weight A cap link b k e w hcap))
  have hstar : (V.map Complex.ofReal)ᴴ = Vᵀ.map Complex.ofReal := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal]
  rw [hp,hstar]
  change ‖V.map Complex.ofRealHom * Vᵀ.map Complex.ofRealHom‖ = ‖V * Vᵀ‖
  rw [← Matrix.map_mul]
  exact (Board.norm_map_ofReal _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
