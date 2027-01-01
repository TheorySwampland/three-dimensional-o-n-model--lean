module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Average
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An entry of the Gram matrix is one signed average. Use the same
weights for its formal series, finite prediction and actual field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Program

open Finset PowerSeries Meet
open scoped Classical

variable {α β : Type} (P : Program α β) (u : Multiset α → Graph.Slot)

def average : Graph.Average where
  Ω := P.I
  word i := u (P.free i)
  domain := ⊤
  integral := P.collect 1
  coefficient k := ⟨fun i => coeff k (u (P.free i)).series,Submodule.mem_top⟩
  predicted := ⟨fun i => (u (P.free i)).prediction,Submodule.mem_top⟩
  actual := ⟨fun i => (u (P.free i)).actual,Submodule.mem_top⟩
  graded _ _ := rfl
  ring _ := rfl
  field _ := rfl

theorem average_eq (K : ℝ) :
    (P.average u).slot K =
      ⟨P.mean C (fun w => (u w).series),
        P.mean (RingHom.id ℝ) (fun w => (u w).prediction),
        P.mean (RingHom.id ℝ) (fun w => (u w).actual),K⟩ := by
  have hs : ((P.average u).slot K).series = P.mean C (fun w => (u w).series) := by
    apply PowerSeries.ext
    intro k
    change coeff k (PowerSeries.mk fun n => 1 * ∑ i, P.weight i * coeff n (u (P.free i)).series) = _
    simp only [coeff_mk,one_mul,mean,map_sum,coeff_C_mul]
  have hp : ((P.average u).slot K).prediction = P.mean (RingHom.id ℝ) (fun w => (u w).prediction) :=
    one_mul _
  have ha : ((P.average u).slot K).actual = P.mean (RingHom.id ℝ) (fun w => (u w).actual) :=
    one_mul _
  rw [← hs,← hp,← ha]
  rfl

variable {P u} {L : ℕ} {H K M : ℝ}

theorem Budget.average (h : P.Budget L H) (hk : 1 ≤ K)
    (hm : H * K^(L+1) ≤ M)
    (hu : ∀ i, 1 ≤ (u (P.free i)).cost ∧ (u (P.free i)).cost ≤ K^((P.free i).card+1)) :
    (P.average u).Bounded M := by
  refine ⟨fun i => (hu i).1,?_⟩
  intro f d hd hf
  change |1 * ∑ i, P.weight i * f.val i| ≤ _
  rw [one_mul]
  have h₀ := zero_le_one.trans hk
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := P.variation * (d * K^(L+1))) ?_ ?_)
  · rw [variation,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    have hl : (P.free i).card ≤ L := (Nat.le_add_right ..).trans (h.count i)
    exact mul_le_mul_of_nonneg_left ((hf i).trans (mul_le_mul_of_nonneg_left
      ((hu i).2.trans (pow_le_pow_right₀ hk (Nat.succ_le_succ hl))) hd)) (abs_nonneg _)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h.signed
    (pow_nonneg h₀ _)).trans hm) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Program
end
