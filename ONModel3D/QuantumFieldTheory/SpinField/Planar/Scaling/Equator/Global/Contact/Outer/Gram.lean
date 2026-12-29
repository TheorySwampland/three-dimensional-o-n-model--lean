module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Moment
import Mathlib.Tactic.Linarith

/-! Only lower bounds are needed for the two quadratic terms.
The reference uses the tensor square of the same contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Matrix MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Mutual
open scoped Matrix.Norms.L2Operator MatrixOrder Topology Kronecker

open PulseWord.Algebra
open Loop.Time.Light.Lift (expect triple sum_triple)
open scoped TensorProduct

namespace Record

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : VonNeumannAlgebra H} {Ω : H}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {n : ℕ} {l : Filter ι} {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ}
  {X : ∀ i, Fin n → Matrix (I i) (I i) ℝ}
  {Y : ∀ i, Fin n → Matrix (J i) (J i) ℝ}

variable (h : Record l ρ Ω A B X Y E)

def trial : Trial A B :=
  ⟨n,h.a,h.b,h.mem_a,h.mem_b⟩

theorem joint_le : ‖h.trial.joint Ω‖ ^ 2 ≤ ‖∑ j, h.z j‖ ^ 2 := by
  have he : h.trial.joint Ω = h.P (∑ j, h.z j) := by
    simp only [trial,Trial.joint,map_sum,h.pz]
    rfl
  rw [he]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa only [one_mul] using h.P.le_of_opNorm_le h.norm_le (∑ j, h.z j)

theorem reference_le :
    ‖h.trial.reference Ω‖ ^ 2 ≤ ‖∑ j, (h.x j) ⊗ₜ[ℂ] (h.y j)‖ ^ 2 := by
  have he : h.trial.reference Ω =
      (TensorProduct.mapL h.P h.P) (∑ j, h.x j ⊗ₜ[ℂ] h.y j) := by
    simp only [trial,Trial.reference,map_sum,TensorProduct.mapL_tmul,h.px,h.py]
    rfl
  rw [he]
  have hp : ‖TensorProduct.mapL h.P h.P‖ ≤ 1 :=
    (TensorProduct.norm_mapL_le h.P h.P).trans
      ((mul_le_of_le_one_left (norm_nonneg _) h.norm_le).trans h.norm_le)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa only [one_mul] using (TensorProduct.mapL h.P h.P).le_of_opNorm_le hp
    (∑ j, h.x j ⊗ₜ[ℂ] h.y j)

include h in
theorem upper (hΩ : ‖Ω‖ = 1) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ i in l, objective (ρ i) (product (ρ i)) t (pack (X i) (Y i)) ≤
      resolvent Ω A B t + ε := by
  refine ((h.objective_limit t).eventually_lt_const
    (lt_add_of_le_of_pos (le_trans ?_ (h.trial.le_resolvent hΩ ht)) hε)).mono
      fun _ ha => ha.le
  exact sub_le_sub le_rfl
    (add_le_add (mul_le_mul_of_nonneg_left h.joint_le ht.le) h.reference_le)

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
