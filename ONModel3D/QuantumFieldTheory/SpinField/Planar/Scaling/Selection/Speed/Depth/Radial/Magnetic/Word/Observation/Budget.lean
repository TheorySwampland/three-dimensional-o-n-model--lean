module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Determinant

/-! Reserve a common variation allowance for the two local marginals, the real exchange and the signed determinant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {p q : Letters A} {M ε : ℝ}
open Magnetic.Word.Toll (evaluate)
open Meet.Reading (project)
variable {α : ℝ} {d : ℕ} {f g : X → Direction}
variable {η H δ : ℝ} {N : ℕ} {v z : ℤ → Letters A}

structure Budget (α M δ H ε η : ℝ) (k d : ℕ) : Prop where
  pos : 0 < α
  small : α ≤ 1/4
  mass : 0 ≤ M
  price : 1 ≤ H
  margin : 0 ≤ δ
  rare : α^d*M ≤ δ
  triangle : α^(k+1)*M + (k+1:ℝ)*η + α^(k+1)*M ≤ δ
  exchange : η ≤ δ
  unit : δ ≤ ε
  shift : (k+1:ℝ)*η ≤ ε
  cost : 24*(H*δ+H⁻¹*M) ≤ ε

def order (r : ℕ) := 2*(r+3)+1

set_option maxHeartbeats 600000 in
theorem budget (r : ℕ) (hk : order r ≤ k)
    (ha : 0 < α) (hα : α ≤ 1/50) (hh : (k+1:ℝ)*α ≤ 1/4)
    (he : η ≤ α^(order r)) :
    Budget α α⁻¹ (α^(2*(r+3))) (α^(r+3))⁻¹ (α^(r+1)) η k (order r) := by
  have h₁ : α ≤ 1 := by linarith
  have h₂ : 0 ≤ α^(2*(r+3)) := by positivity
  have he' : (k+1:ℝ)*η ≤ (1/4)*α^(2*(r+3)) := by
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    rw [order,pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh h₂
  have hl : α^(k+1)*α⁻¹ ≤ (1/4)*α^(2*(r+3)) := by
    rw [pow_succ,mul_inv_cancel_right₀ ha.ne']
    exact (pow_le_pow_of_le_one ha.le h₁ hk).trans (by
      rw [order,pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith) h₂)
  have hu : α^(2*(r+3)) ≤ α^(r+1) := pow_le_pow_of_le_one ha.le h₁ (by omega)
  refine ⟨ha,by linarith,by positivity,(one_le_inv₀ (pow_pos ha _)).mpr (pow_le_one₀ ha.le h₁),
    h₂,?_,by linarith only [he',hl,h₂],?_,hu,by linarith only [he',h₂,hu],?_⟩
  · rw [order,pow_succ,mul_inv_cancel_right₀ ha.ne']
  · exact he.trans (pow_le_pow_of_le_one ha.le h₁ (Nat.le_succ _))
  rw [inv_inv,Nat.mul_comm 2,pow_mul,sq,inv_mul_cancel_left₀ (pow_pos ha _).ne']
  have hz : α^(r+3)*α⁻¹ = α^(r+2) := by rw [pow_succ,mul_inv_cancel_right₀ ha.ne']
  rw [hz]
  have h₃ : α^(r+3) ≤ α^(r+2) := pow_le_pow_of_le_one ha.le h₁ (by omega)
  linarith only [h₃,mul_le_mul_of_nonneg_left hα (pow_pos ha (r+1)).le,pow_pos ha (r+1),
    pow_succ α (r+1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
