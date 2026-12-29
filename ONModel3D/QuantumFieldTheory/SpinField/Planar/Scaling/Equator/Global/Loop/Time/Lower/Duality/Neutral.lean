module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Close.Norm
public import Mathlib.Analysis.Matrix.Order

/-! The idle crossing labels leave just a weighted, unmarked exterior panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix
open Recovery.Plane.Balance
open scoped Kronecker Matrix.Norms.L2Operator

variable {P I J R S : Type}

/-- Only the active labels carry a nontrivial weight. -/
def withIdle (R : Type) [DecidableEq R] (W : Matrix P P ℝ) :
    Matrix (P × R) (P × R) ℝ :=
  W ⊗ₖ (1 : Matrix R R ℝ)

theorem withIdle_pos (R : Type) [DecidableEq R] {W : Matrix P P ℝ}
    (hw : W.PosDef) : (withIdle R W).PosDef :=
  hw.kronecker Matrix.PosDef.one

variable [Fintype P] [Fintype J] [Fintype R] [Fintype S]

theorem inactive_pair [DecidableEq R] [DecidableEq S] [DecidableEq P]
    (u : R ≃ S) (W : Matrix P P ℝ) (N : P × S → Matrix J J ℂ) :
    paired (withIdle R W)⁻¹ (fun z => N ((Equiv.refl P).prodCongr u z)) =
      paired (withIdle S W⁻¹) N := by
  let e := (Equiv.refl P).prodCongr u
  have h : (withIdle R W)⁻¹ = (withIdle S W⁻¹).submatrix e e := by
    rw [withIdle,inv_kronecker,inv_one]
    ext ⟨i,x⟩ ⟨j,y⟩
    change W⁻¹ i j * (1 : Matrix R R ℝ) x y =
      W⁻¹ i j * (1 : Matrix S S ℝ) (u x) (u y)
    simp only [Matrix.one_apply,Equiv.apply_eq_iff_eq]
  rw [h,paired_reindex]
  exact congrArg (paired (withIdle S W⁻¹)) (funext fun z =>
    congrArg N (e.apply_symm_apply z))

/-- The reciprocal half-slit pairing reduces to an empty doubled panel. -/
theorem inactive_norm {K : Type} [Fintype I] [Fintype K] [DecidableEq J]
    [DecidableEq R] [DecidableEq P]
    (A : I × K → Matrix J J ℝ) (cap : S → Matrix J J ℝ)
    (link : Matrix (J × J) (J × J) ℝ) (b k : ℕ)
    [DecidableEq (Idle I K S b k)] (e : P ≃ (Fin b → I)) (W : Matrix P P ℝ)
    (u : R ≃ Idle I K S b k) (hcap : reflected cap = link) :
    let N (z : P × R) := (half A cap b k e ((Equiv.refl P).prodCongr u z)).map Complex.ofReal
    let V := panel A link b k e W⁻¹
    ‖paired (withIdle R W)⁻¹ N * (paired (withIdle R W)⁻¹ N)ᴴ‖ = ‖V*Vᵀ‖ := by
  intro N V
  have h := inactive_pair u W (fun z => (half A cap b k e z).map Complex.ofReal)
  unfold N
  rw [h]
  exact paired_norm A cap link b k e W⁻¹ hcap

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
