module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Degree
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Degree
import Mathlib.Tactic.Abel

/-! Polarize just one energy argument of a conditional response by
finite differences. All remaining arguments stay on the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Reading.Orbit.Insertion (Degree)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open scoped Classical

variable {X I : Type} [Fintype X]

def singleSlot (p : Law X) (u : X → I) (n : ℕ) (D W G : X → ℝ) :=
  ((-1:ℝ)^n / ((n+1).factorial:ℝ)) •
    ∑ S ∈ (range n).powerset, ((-1:ℤ)^S.card) •
      (Fibre.response p u (n+1) ((S.card:ℝ) • D + W) G -
        Fibre.response p u (n+1) ((S.card:ℝ) • D) G)

omit [Fintype X] in
theorem flag_degree (i : ℕ) (W : X → ℝ) :
    Degree 1 (fun S : Finset ℕ => if i ∈ S then W else 0) :=
  .basic {i} (by simp) (fun _ _ he => by simp only [he i (mem_singleton_self _)])

omit [Fintype X] in
theorem count_degree (n : ℕ) (D : X → ℝ) :
    Degree 1 (fun S : Finset ℕ => ((S ∩ range n).card:ℝ) • D) := by
  have h := Degree.sum (range n) (fun i S => if i ∈ S then D else 0) (fun i _ => flag_degree i D)
  convert h using 1
  funext S
  rw [← sum_filter,show {i ∈ range n | i ∈ S} = S ∩ range n by ext; simp [and_comm]]
  simp only [sum_const,Nat.cast_smul_eq_nsmul]

theorem singleSlot_add (p : Law X) (u : X → I) (n : ℕ) (D W V G : X → ℝ) :
    singleSlot p u n D (W+V) G = singleSlot p u n D W G + singleSlot p u n D V G := by
  have hh := ((count_degree n D).add (flag_degree n W)).add (flag_degree (n+1) V)
  have hn : n ∉ range n := by simp
  have hv : n+1 ∉ insert n (range n) := by simp
  have ht := (Fibre.response_degree p u hh G (n+1)).alternating
    (insert (n+1) (insert n (range n))) (by simp [card_insert_of_notMem hv])
  rw [sum_powerset_insert hv,sum_powerset_insert hn,sum_powerset_insert hn,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib] at ht
  rw [singleSlot,singleSlot,singleSlot,← smul_add]
  refine congrArg (_ • ·) ?_
  rw [← sub_eq_zero,← sum_add_distrib,← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl ?_) ht
  intro S hS
  have hs := mem_powerset.mp hS
  have h₁ : n ∉ S := fun h => hn (hs h)
  have h₂ : n+1 ∉ S := fun h => hv (mem_insert_of_mem (hs h))
  have h₃ : n+1 ∉ insert n S := fun h => hv (insert_subset_insert n hs h)
  have hh₀ : n+1 ∉ range n := by simp
  simp only [Pi.add_apply,insert_inter_of_notMem hn,insert_inter_of_notMem hh₀,
    inter_eq_left.mpr hs,card_insert_of_notMem h₃,card_insert_of_notMem h₂,
    card_insert_of_notMem h₁,pow_succ,mul_neg_one,neg_smul,smul_sub]
  simp [h₁,h₂,add_assoc]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
