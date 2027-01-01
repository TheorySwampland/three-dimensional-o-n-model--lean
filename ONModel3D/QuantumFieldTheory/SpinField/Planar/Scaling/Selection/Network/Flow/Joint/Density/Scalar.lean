module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Rectangle
import Mathlib.Tactic.FinCases

/-! A single invertible diagonal entry fixes the shift for both colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Recovery.Letter.Restart.Symmetry (Signed)
open scoped Matrix Classical

namespace Color

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {M : Signed (Fin 2) → Matrix κ κ ℝ} {N : Fin 2 → κ → ℝ} {W : Fin 2 → κ → J}

open Mark (mirror swap)

def Scalar (N : Fin 2 → κ → ℝ) (W : Fin 2 → κ → J) : Prop :=
  ∀ i j, pair N W i j = if i = j then pair N W 0 0 else 0

theorem scalar (h : Orthogonal M) (hn : Covariant M N) (hw : Covariant M W) : Scalar N W := by
  have he : pair N W 1 1 = pair N W 0 0 := by
    simpa [swap,Signed.sign] using covariance h hn hw swap 0 0
  have hh (a c : Fin 2) (hc : a ≠ c) : pair N W a c = 0 := by
    have hv : pair N W a c = -pair N W a c := by
      have hy := covariance h hn hw mirror a c
      fin_cases a <;> fin_cases c <;> first | contradiction | simpa [mirror,Signed.sign] using hy
    have hx : (2 : ℝ) • pair N W a c = 0 := by
      rw [two_smul,← eq_neg_iff_add_eq_zero]
      exact hv
    exact (smul_eq_zero.mp hx).resolve_left two_ne_zero
  intro i j
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    fin_cases i
    · rfl
    · exact he
  rw [ite_eq_right hij,hh i j hij]

theorem proportional {R : Fin 2 → κ → J}
    (hw : Scalar N W) (hr : Scalar N R) (hu : IsUnit (pair N W 0 0)) :
    ∃ δ : J, ∀ c, Block.lower J N *ᵥ R c = δ • (Block.lower J N *ᵥ W c) := by
  obtain ⟨v,hv⟩ := hu
  refine ⟨pair N R 0 0 * ↑(v⁻¹),fun c => ?_⟩
  funext i
  have he (Y : Fin 2 → κ → J) : (Block.lower J N *ᵥ Y c) i = pair N Y i c := by
    simp only [Matrix.mulVec,dotProduct,Block.lower,Matrix.of_apply,smul_mul_assoc,one_mul,pair]
  rw [Pi.smul_apply,he,he,hr i c,hw i c,smul_eq_mul]
  split
  · rw [← hv,mul_assoc,Units.inv_mul,mul_one]
  rw [mul_zero]

end Color

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
