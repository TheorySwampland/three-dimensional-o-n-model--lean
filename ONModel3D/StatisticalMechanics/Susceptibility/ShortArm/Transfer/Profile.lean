module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Definition
import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Action
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic

/-! The extra wall field is an ordinary site profile. It leaves the
distinguished component empty. The bounds on the exterior wiring do
not change, including the support condition at interior vertices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer

open ExternalField (Profile source)
open PhaseDiagram.Decay.Radial (rad)

variable {N : ℕ+} {a j : Fin N} {n r : ℕ} {K : Type} [Fintype K]
  {β h : ℝ} {w : Profile N} {J : K → ↥(box r) → ℝ}

def barrier (j : Fin N) (n r : ℕ) : Profile N :=
  fun x k => if rad x = r ∧ k = j then (n:ℝ)^200 else 0

theorem barrier_source (j : Fin N) (n r : ℕ) (σ : Pattern N (box r)) :
    source (box r) (barrier j n r) 0 σ =
      ∑ x ∈ Wire.face r, (n:ℝ)^200 * LeeYang.bias x j σ := by
  rw [Wire.face,Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [barrier,Pi.zero_apply,zero_mul,sub_zero]
  rw [Finset.sum_eq_single j]
  · by_cases hx : rad x.val = r <;> simp [hx,LeeYang.bias]
  · intro k _ hk
    simp [hk]
  simp

theorem clamp_eq (β : ℝ) (a j : Fin N) (n r : ℕ) (w : Profile N) (J : K → ↥(box r) → ℝ) :
    Clamp.action β a j n r w J = Wire.action β a (box r) (w + barrier j n r) J := by
  funext σ
  have he := ExternalField.Mixed.action_add β (box r) w (barrier j n r) 0 0 σ
  rw [zero_add,barrier_source] at he
  rw [Clamp.action,Wall.add,Wire.action,Wire.action,he,add_right_comm]

theorem barrier_empty (hw : Wire.Data β a j h r w J) (haj : a ≠ j) (n : ℕ) (x : Site) :
    (w + barrier j n r) x a = 0 := by
  simp [barrier,hw.empty,haj]

theorem face_card (hn : 2 ≤ n) (hr : r ≤ n^8) :
    (Wire.face r).card ≤ n^30 := by
  have h₁ : 1 ≤ n^8 := one_le_pow₀ (by omega)
  have h₂ : 3 ≤ n^2 := (by decide : 3 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_left hn _)
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  rw [Finset.card_univ,Fintype.card_coe,PhaseDiagram.Pressure.box_card,
    show (30:ℕ) = 10 * 3 from rfl,pow_mul]
  apply Nat.pow_le_pow_left
  exact (show 2*r+1 ≤ 3*n^8 by omega).trans ((Nat.mul_le_mul_right _ h₂).trans_eq
    (pow_add n 2 8).symm)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer
end
