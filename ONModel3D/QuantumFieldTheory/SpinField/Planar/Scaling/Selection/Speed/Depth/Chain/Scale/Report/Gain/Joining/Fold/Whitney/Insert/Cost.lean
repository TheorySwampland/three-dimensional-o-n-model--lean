module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Agree
import Mathlib.Tactic.Positivity

/-! Keep the same power allowance at all truncation orders and reserve a growing radius to pay for the omitted products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1300000

open Filter Asymptotics Finset Real WordJet PowerSeries
open Meet (PositiveScale)
open Lag.Recenter (room room_positive pay_room)
open Selection.Path.Move (Agree)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a : σ → ℝ}
    {p q p' q' : σ → Direction} {P Q : ℕ}

def debit (a : σ → ℝ) (P : ℕ) (u : σ) := (a u ^ P)⁻¹

def Cost (f : Filter σ) (a : σ → ℝ) (p : σ → Direction) (P : ℕ) : Prop :=
  ∀ k : ℕ, (fun u => testNorm k (room a u)⁻¹ (p u)) =O[f] debit a P

def value (p : σ → Direction) (k : ℕ) (u : σ) := WordJet.read k (p u)

theorem debit_mul (a : σ → ℝ) (P Q : ℕ) :
    (fun u => debit a P u * debit a Q u) = debit a (P+Q) := by
  funext u
  simp [debit,pow_add,mul_comm]

theorem debit_pay (ha : PositiveScale f a) (N P : ℕ) :
    (fun u => a u^(N+P) * debit a P u) =ᶠ[f] fun u => a u^N := by
  filter_upwards [ha.pos] with u hu
  rw [debit,pow_add,mul_assoc,mul_inv_cancel₀ (pow_pos hu P).ne',mul_one]

theorem debit_mono (ha : PositiveScale f a) (h : P ≤ Q) :
    debit a P =O[f] debit a Q := by
  refine IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [ha.pos,ha.zero.eventually_le_const one_pos] with u hu hv
  simp only [debit,norm_inv,Real.norm_of_nonneg (pow_nonneg hu.le _)]
  exact (inv_le_inv₀ (pow_pos hu P) (pow_pos hu Q)).mpr (pow_le_pow_of_le_one hu.le hv h)

theorem room_large (ha : PositiveScale f a) :
    ∀ᶠ u in f, 1 ≤ (room a u)⁻¹ := by
  filter_upwards [(room_positive ha).pos,(room_positive ha).zero.eventually_le_const one_pos]
    with u hu hv
  exact (one_le_inv₀ hu).mpr hv

theorem Cost.raise (h : Cost f a p P) (ha : PositiveScale f a) (hp : P ≤ Q) :
    Cost f a p Q := fun k => (h k).trans (debit_mono ha hp)

theorem Cost.read (h : Cost f a p P) (ha : PositiveScale f a) (k : ℕ) :
    value p k =O[f] debit a P := by
  refine IsBigO.trans (IsBigO.of_norm_eventuallyLE ?_) (h k)
  filter_upwards [room_large ha] with u hu
  rw [Real.norm_eq_abs]
  exact read_le_radius realNorm k hu (p u)

theorem Cost.add (h : Cost f a p P) (g : Cost f a q P) :
    Cost f a (p+q) P := by
  intro k
  refine IsBigO.trans (IsBigO.of_norm_eventuallyLE ?_) ((h k).add (g k))
  filter_upwards with u
  rw [Real.norm_of_nonneg (apply_nonneg _ _)]
  exact map_add_le_add ..

theorem Cost.mul (h : Cost f a p P) (g : Cost f a q Q) :
    Cost f a (p*q) (P+Q) := by
  intro k
  refine IsBigO.trans (IsBigO.of_norm_eventuallyLE ?_) (((h k).mul (g k)).congr_right
    (congrFun (debit_mul a P Q)))
  filter_upwards with u
  rw [Real.norm_of_nonneg (apply_nonneg _ _)]
  exact map_mul_le_mul ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
