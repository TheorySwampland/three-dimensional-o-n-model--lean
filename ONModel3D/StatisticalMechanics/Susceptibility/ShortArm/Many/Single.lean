module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Score.Split
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Translate.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer.Definition
import Mathlib.Tactic

/-! A small cube can be tested against any nonnegative function of
the exterior bonds. The exterior spin factor must be blind to the
chosen signs. No independence of spin patterns is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Many

open Filter ExternalField
open ShortArm.Flag (Bond bonds)
open Cut (cube outer Factor)
open Pack (localArm)
open PhaseDiagram.Decay.Radial (rad)

variable {N : ℕ+} {β h p : ℝ} {a j : Fin N} {n : ℕ}
  {Λ : Finset Site} {w : Profile N} {ψ : Pattern N Λ → ℝ} {z : Site}

def Small (β : ℝ) (a j : Fin N) (h : ℝ) (n : ℕ) (p : ℝ) : Prop :=
  ∀ (K : Type) [Fintype K] (v : Profile N) (J : K → ↥(box n) → ℝ),
    Wire.Data β a j h n v J → LeeYang.mean (Wire.action β a (box n) v J)
      (Flag.reach β a n 0) ≤ p

theorem small (hr : Transfer.Reach β a j h) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, Small β a j h n (1/(n:ℝ)^P) := by
  filter_upwards [hr P] with n hn K _ v J hv
  have hh : n ≤ n^8 := Nat.le_self_pow (by decide) n
  exact hn n le_rfl hh K v J hv ⟨0,by simp [PhaseDiagram.Decay.Radial.mem_box_iff]⟩
    (by simp)

theorem single (hf : Cut.Free β a j h) (hs : Small β a j h n p)
    (hi : cube z n ⊆ Λ) (hw : ∀ x, w x a = 0)
    (hinner : ∀ x ∈ cube z n, w x = axial j h x) (hψ : Factor a (cube z n) ψ)
    {G : Finset Bond → ℝ} (hg : ∀ A, 0 ≤ G A)
    (he : ∀ A, G (A ∩ outer Λ (cube z n)) = G A) :
    score β a Λ w ψ (fun A => G A * localArm n z A) ≤ p * score β a Λ w ψ G := by
  let B := outer Λ (cube z n)
  let C := bonds (cube z n)
  have hb := Score.outer_sub Λ (cube z n)
  have hc := Flag.bonds_mono hi
  have heq : (fun A => G A * localArm n z A) =
      fun A => G (A ∩ B) * localArm n z (A ∩ C) := by
    funext A
    unfold B C
    rw [he]
    simp only [localArm,Finset.inter_assoc,Finset.inter_self]
  have hg' : (fun A => G (A ∩ B)) = G := funext he
  have ho := Score.outside (a := a) (w := w) (β := β) hψ.cont hb G
  rw [show (fun A => G (A ∩ outer Λ (cube z n))) = G from hg'] at ho
  rw [heq,Score.split hψ.cont hb hc (Score.disjoint ..),ho,Finset.mul_sum]
  refine Finset.sum_le_sum fun D hD => ?_
  rw [mul_left_comm p]
  apply mul_le_mul_of_nonneg_left _ (hg D)
  simp_rw [Translate.localArm_eq β a hi]
  exact hf Λ z n hi w hw hinner D (Finset.mem_powerset.mp hD) ψ hψ _ p
    (Flag.continuous_reach β a n 0) hs

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Many
end
