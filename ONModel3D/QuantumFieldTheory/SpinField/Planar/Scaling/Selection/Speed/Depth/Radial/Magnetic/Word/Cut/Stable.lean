module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Uniform

/-! The inverse used by every factor is computed from the same
linear Gram table. Close agreement of all ordinary words at degree
zero gives the exact matrix equations and a fixed initial bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Finset WordJet PowerSeries
open Meet.Graph (Entries inverse_difference)
open scoped Classical

variable {α β κ : Type} [Fintype κ] {P : Program α β} {W : Wall α β κ}
    {L : ℕ} {H K M : ℝ} {R : Type*} [CommRing R] {N : RingSeminorm R}
    {e : ℝ →+* R} {f g : Multiset α → Direction}

variable [DecidableEq κ] {u : Multiset α → ℝ} {U : Matrix κ κ ℝ}
    {δ : ℝ} {k : ℕ}
local notation "n" => (Fintype.card κ : ℝ)
namespace Wall

structure Exact (W : Wall α β κ) (u : Multiset α → ℝ) (U : Matrix κ κ ℝ) : Prop where
  right : W.matrix (RingHom.id ℝ) u * U = 1
  bound : Entries realNorm U 2

def feeAt (κ : Type) [Fintype κ] (L : ℕ) (H K : ℝ) :=
  1 + 8 * (Fintype.card κ:ℝ)^2 * cost L H K

omit [DecidableEq κ] in
theorem fee_ge_one (L : ℕ) (H : ℝ) (hK : 1 ≤ K) : 1 ≤ feeAt κ L H K :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (cost_nonneg L H hK))

def Approximates (W : Wall α β κ) (f : Multiset α → Direction)
    (u : Multiset α → ℝ) (K δ : ℝ) :=
  W.Checks (fun w => |coeff 0 (f w) - u w| ≤ δ*K^(w.card+1))

def Stable (W : Wall α β κ) (f : Multiset α → Direction) :=
  let A := W.matrix C f
  A * Arm.inverse A = 1 ∧
  (Arm.inverse A).map (coeff 0) * A.map (coeff 0) = 1 ∧
  Entries realNorm ((Arm.inverse A).map (coeff 0)) 4

theorem Exact.stable (h : W.Exact u U) (hw : W.Bounded L H) (hK : 1 ≤ K)
    (hd : 0 ≤ δ) (hc : W.Approximates f u K δ) (hp : δ * feeAt κ L H K ≤ 1) :
    W.Stable f ∧ Entries realNorm ((Arm.inverse (W.matrix C f)).map (coeff 0)-U)
      (2 * δ * feeAt κ L H K) := by
  have he : Entries realNorm (W.matrix (RingHom.id ℝ) u - (W.matrix C f).map (coeff 0))
      (δ * cost L H K) := by
    rw [matrix_zero,matrix_sub]
    refine hw.matrix hK hd (fun x => realNorm_eq _) ?_
    intro i j z
    rw [realNorm_eq,abs_sub_comm]
    exact hc i j z
  have h₁ : n^2 * 2 * (δ * cost L H K) ≤ 1/2 := by
    unfold feeAt at hp
    linarith only [hd,hp]
  obtain ⟨h₂,h₃,h₄,h₅⟩ := Arm.inverse_uniform (mul_eq_one_comm.mp h.right) h.bound he h₁
  rw [show (2:ℝ)*2 = 4 by norm_num] at h₄ h₅
  refine ⟨⟨h₂,h₃,h₄⟩,fun i j => (h₅ i j).trans ?_⟩
  unfold feeAt
  linarith only [hd]

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
