module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Assign.Basic

/-! In the signed exponential the symmetric and antisymmetric pairs
are both nonnegative. They give opposite signs for the two terms with
both leading positive legs on the same sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Positive

open NonGaussian
open Replica.Free (Dose Legs physical observed_nonneg observed_true_pair observed_false_pair)
open Replica.Probe (assign)

variable {ν : State}

def pair (ν : State) (w : Dose) (P N : List Site) (p q : Site) (a b : Bool) : ℝ :=
  ∑ σ, ∑ τ, physical ν w ((a,p) :: (b,q) :: assign P σ) (assign N τ)

def fixed (ν : State) (w : Dose) (P N : List Site) (p q v : Site) (a b c : Bool) : ℝ :=
  ∑ σ, ∑ τ, physical ν w ((a,p) :: (b,q) :: assign P σ) ((c,v) :: assign N τ)

theorem split (ν : State) (w : Dose) (P N : List Site) (p q v : Site) (a b : Bool) :
    pair ν w P (v::N) p q a b =
      fixed ν w P N p q v a b false + fixed ν w P N p q v a b true := by
  rw [pair, fixed, fixed, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ =>
    Terminal.sum_assign_cons v N (physical ν w ((a,p) :: (b,q) :: assign P σ))

theorem bound (hν : IsFreeBoundaryState betaChi ν) (w : Dose) (P N : List Site) (p q : Site) :
    |pair ν w P N p q true true + pair ν w P N p q false false| ≤
      pair ν w P N p q true false + pair ν w P N p q false true := by
  have hp := observed_nonneg hν w ((true,p)::(true,q)::P.map (Prod.mk true)) (N.map (Prod.mk true))
  have hn := observed_nonneg hν w ((false,p)::(false,q)::P.map (Prod.mk true)) (N.map (Prod.mk true))
  rw [observed_true_pair] at hp
  rw [observed_false_pair] at hn
  simp only [Fintype.sum_bool] at hp
  simp only [Fintype.sum_bool, Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false,
    neg_one_mul, one_mul, Finset.sum_neg_distrib] at hn
  unfold pair
  exact abs_le.mpr ⟨by linarith only [hp], by linarith only [hn]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Positive
end
