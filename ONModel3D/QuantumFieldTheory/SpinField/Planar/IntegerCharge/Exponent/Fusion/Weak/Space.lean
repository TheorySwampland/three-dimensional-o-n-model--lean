module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Setup
public import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Real Gram realization. Positivity is tested on each finite support,
then separated completion identifies vectors of seminorm zero. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

open UniformSpace
open scoped InnerProductSpace

variable {I : Type} {D : I → ℝ} {K : I → I → ℝ}

private def pairing (K : I → I → ℝ) (f g : I →₀ ℝ) : ℝ :=
  f.sum fun i a => g.sum fun j b => a * b * K i j

@[instance_reducible] private def core (h : Window.Bounded D K) : PreInnerProductSpace.Core ℝ (I →₀ ℝ) where
  inner := pairing K
  conj_inner_symm f g := by
    rw [RCLike.conj_to_real,pairing,pairing,Finsupp.sum_comm]
    simp only [h.symm,mul_comm]
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real,pairing,Finsupp.sum,← Finset.sum_coe_sort f.support]
    exact h.pos ↥f.support Subtype.val (fun i => f i)
  add_left f g k := by
    unfold pairing
    rw [Finsupp.sum_add_index'] <;> simp [add_mul,Finsupp.sum_add]
  smul_left f g c := by
    unfold pairing
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum,← mul_assoc]

theorem realize (h : Window.Bounded D K) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (v : I → E), ∀ i j, ⟪v i, v j⟫_ℝ = K i j := by
  let : PreInnerProductSpace.Core ℝ (I →₀ ℝ) := core h
  let : SeminormedAddCommGroup (I →₀ ℝ) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ (I →₀ ℝ) := InnerProductSpace.ofCore (core h)
  refine ⟨Completion (I →₀ ℝ),inferInstance,inferInstance,inferInstance,
    fun i => ↑(Finsupp.single i (1 : ℝ)),fun i j => ?_⟩
  rw [Completion.inner_coe]
  change pairing K (Finsupp.single i 1) (Finsupp.single j 1) = K i j
  simp [pairing,Finsupp.sum_single_index]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak
end
