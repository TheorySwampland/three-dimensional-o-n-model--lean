module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.System

/-! Telescope an insertion through a finite interval of annuli, with its original low readings at each cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω κ : Type} [Fintype Ω] [Fintype κ]

namespace System

variable (S : System Ω κ)

def transfer (i : ℕ) : ℕ → (Ω → Direction) →ₗ[Direction] (Ω → Direction)
  | 0 => LinearMap.id
  | j+1 => if i ≤ j then (S.step j).comp (transfer i j) else LinearMap.id

theorem transfer_empty {i n : ℕ} (h : n ≤ i) : S.transfer i n = LinearMap.id := by
  cases n with
  | zero => rfl
  | succ n => rw [transfer,ite_eq_right (by omega : ¬ i ≤ n)]

theorem transfer_step {i j : ℕ} (h : i ≤ j) (X : Ω → Direction) :
    S.transfer i (j+1) X = S.step j (S.transfer i j X) := by
  rw [transfer,ite_eq_left h]
  rfl

theorem telescope (n : ℕ) (X : Ω → Direction) :
    X = S.transfer 0 n X + ∑ i ∈ range n, S.transfer (i+1) n (S.correction i X) := by
  induction n with
  | zero => rw [sum_range_zero,add_zero,S.transfer_empty le_rfl,LinearMap.id_apply]
  | succ n ih =>
    rw [sum_range_succ,S.transfer_empty le_rfl,LinearMap.id_apply,
      S.transfer_step (Nat.zero_le n),← add_assoc]
    have hsum : ∑ i ∈ range n, S.transfer (i+1) (n+1) (S.correction i X) =
        S.step n (∑ i ∈ range n, S.transfer (i+1) n (S.correction i X)) := by
      rw [map_sum]
      exact sum_congr rfl fun i hi => S.transfer_step (mem_range.mp hi) _
    rw [hsum,← map_add,← ih,step,LinearMap.sub_apply,LinearMap.id_apply,sub_add_cancel]

def arm (O : Ω → Direction) (i n : ℕ) (a : κ) : Direction :=
  pairing S.law O (S.transfer (i+1) n (S.inside i a))

def bridge (O : Ω → Direction) (i n : ℕ) (b : κ) : Direction :=
  ∑ a, S.arm O i n a * S.inverse i a b

theorem closed_cut (O X : Ω → Direction) (i n : ℕ) :
    pairing S.law O (S.transfer (i+1) n (S.correction i X)) =
      ∑ b, S.bridge O i n b * S.row i b X := by
  rw [correction_apply,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,gain_apply,bridge,arm,row,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  change _ * S.law.law _ * _ = _ * _ * S.law.law _
  ring

theorem expansion_raw (O X : Ω → Direction) (n : ℕ) :
    pairing S.law O X = pairing S.law O (S.transfer 0 n X) +
      ∑ i ∈ range n, ∑ b, S.bridge O i n b * S.row i b X := by
  have h := congrArg (pairing S.law O) (S.telescope n X)
  simpa only [map_add,map_sum,closed_cut] using h

end System

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
