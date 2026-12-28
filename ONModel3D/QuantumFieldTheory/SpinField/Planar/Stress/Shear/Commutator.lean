module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Motion

/-! The finite point-word commutator applies to both colors in the
radial shell. This identifies the local bound on the full shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Shear

open Insertion.Radial (Space Good state state_smooth inner_state spin conformal_spin)
open Angle (Regular Isotropic Antipodal)
open Insertion

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ r : ℝ}

private theorem sum_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i j : Fin 3) (p q a b u d m : Fin 2 → E) (w : ℝ)
    (h : ∀ k l, ⟪p k, q l⟫ = Angle.rhs i j ⟪a k, b l⟫ ⟪u k, d l⟫ ⟪u k, m l⟫) :
    ⟪∑ k, w • p k, ∑ l, w • q l⟫ = Angle.rhs i j
      ⟪∑ k, w • a k, ∑ l, w • b l⟫
      ⟪∑ k, w • u k, ∑ l, w • d l⟫ ⟪∑ k, w • u k, ∑ l, w • m l⟫ := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h]
  by_cases hij : i = j <;> simp only [Angle.rhs, hij, ↓reduceIte, Fin.sum_univ_two] <;> ring

theorem shell_gram (hc : G.IsConformal (fun _ => Δ)) (hr : 0 < r) (hr' : r < 1) :
    Angle.Gram (shellState G Δ r) (shellD G Δ r) (shellP G Δ r) (shellK G Δ r) := by
  refine ⟨shellState_regular hc hr hr', shellD_regular hc hr hr',
    shellP_regular hc hr hr', shellK_regular hc hr hr', ?_⟩
  intro i j x y hx hy
  rw [shell_twist hc hr hr' y hy, shellP_eq, shellP_eq, shellK_eq, shellK_eq, shellD_eq,
    shellState]
  apply sum_gram
  intro k l
  exact Radial.gram_P hc ![k, k] (endpoints_good hr hr' x hx) ![l, l]
    (endpoints_good hr hr' y hy) i j

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
