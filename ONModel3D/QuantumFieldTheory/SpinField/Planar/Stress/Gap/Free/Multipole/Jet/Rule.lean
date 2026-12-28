module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Commutator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! # The flux Lie brackets on a magnetic section -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Tier.Ward.Velocity
open QFTInfra.CFT (axis)
open VectorField

variable {A : Action W} (h : A.Law) (δ : ℝ) (F : Section W H)

def bracket (A : Action W) (δ : ℝ) (v w : Velocity) (F : Section W H) :=
  advance A δ w (advance A δ v F) - advance A δ v (advance A δ w F)

include h

theorem DP (i : Fin 3) :
    bracket A δ D (P i) F = advance A δ (P i) F := by
  apply ext
  intro x z hz
  rw [bracket,commutator A δ _ _ _ _ hz,advance_eq _ _ _ _ _ hz,bracket_DP]
  rw [changeRate,rate_D,rate_P]
  simp [act,h.dp,value,rate]

theorem DK (i : Fin 3) :
    bracket A δ D (K i) F = -advance A δ (K i) F := by
  apply ext
  intro x z hz
  rw [bracket,commutator A δ _ _ _ _ hz,bracket_DK]
  change _ = -((advance A δ (K i) F).val x z)
  rw [advance_eq _ _ _ _ _ hz]
  rw [changeRate,rate_K,rate_D]
  simp only [act,h.dk,value,field,rate]
  simp only [id_eq,zero_sub,map_sub,Pi.sub_apply]
  module

theorem DM (i j : Fin 3) :
    bracket A δ D (M i j) F = 0 := by
  apply ext
  intro x z hz
  rw [bracket,commutator A δ _ _ _ _ hz,bracket_DM]
  have he : A.D (A.M i j x) = A.M i j (A.D x) := by
    fin_cases i <;> fin_cases j <;> simp [Grading.Action.M,h.dt]
  simp [act,he,changeRate]

theorem KP (i j : Fin 3) :
    bracket A δ (K i) (P j) F =
      (if i = j then (2:ℝ) • advance A δ D F else 0) -
        (2:ℝ) • advance A δ (M i j) F := by
  apply ext
  intro x z hz
  rw [bracket,commutator A δ _ _ _ _ hz,bracket_KP,changeRate,rate_K,rate_P]
  have he : (P j).field z i = -(if i = j then (1:ℝ) else 0) := by
    simp [field,axis,Pi.single_apply]
  rw [he]
  simp only [act,h.kp]
  split_ifs <;>
    simp [advance_eq _ _ _ _ _ hz,value,act,rate] <;> module

theorem KK (i j : Fin 3) :
    bracket A δ (K i) (K j) F = 0 := by
  apply ext
  intro x z hz
  rw [bracket,commutator A δ _ _ _ _ hz,bracket_KK,changeRate,rate_K,rate_K]
  have he : (K i).field z j = (K j).field z i := by
    simp [special_value,axis,Pi.single_apply,eq_comm,mul_right_comm]
  simp [act,h.kk i j,he]

theorem MP (i j k : Fin 3) :
    bracket A δ (M i j) (P k) F =
      (if j = k then advance A δ (P i) F else 0) -
      (if i = k then advance A δ (P j) F else 0) := by
  apply ext
  intro x z hz
  rw [bracket,commutator A δ _ _ _ _ hz,bracket_MP,changeRate,rate_M,rate_P]
  simp only [act,h.mp]
  split_ifs <;>
    simp [advance_eq _ _ _ _ _ hz,value,act,rate] <;> module

theorem MK (i j k : Fin 3) :
    bracket A δ (M i j) (K k) F =
      (if j = k then advance A δ (K i) F else 0) -
      (if i = k then advance A δ (K j) F else 0) := by
  apply ext
  intro x z hz
  rw [bracket,commutator A δ _ _ _ _ hz,bracket_MK,changeRate,rate_M,rate_K]
  have he : (M i j).field z k = z j * (if i=k then 1 else 0) - z i * (if j=k then 1 else 0) := by
    simp [Velocity.rotation,axis,Pi.single_apply,eq_comm]
  rw [he]
  simp only [act,h.rotateK]
  split_ifs <;>
    simp [advance_eq _ _ _ _ _ hz,value,act,rate] <;> module

theorem axes (i j : Fin 3) :
    bracket A δ (M (i+1) (i+2)) (M (j+1) (j+2)) F =
      -advance A δ (M i j) F := by
  apply ext
  intro x z hz
  rw [bracket,commutator A δ _ _ _ _ hz,bracket_axes,changeRate,rate_M,rate_M]
  have he (k : Fin 3) : A.M (k+1) (k+2) = A.T k := by fin_cases k <;> rfl
  simp [act,he,h.bracket,advance_eq _ _ _ _ _ hz,value,rate]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end
