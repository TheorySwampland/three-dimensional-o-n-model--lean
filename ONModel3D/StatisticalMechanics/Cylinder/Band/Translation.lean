module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Binomial
import Mathlib.Tactic

/-! A shift by two time steps is the product of the two face-diagonal
shifts. Powers of the two shifts commute on the periodic cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open Diagonal (hop)
open Cyclic (coeff delta)

variable {N L : ℕ+}

abbrev Cube (L : ℕ+) := Diagonal.Site L

def sweep (L : ℕ+) (rev : Bool) : Module.End ℝ (Cube L → ℝ) where
  toFun f x := f (hop rev x 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hop_add (rev : Bool) (x : Cube L) (j k : ℕ) :
    hop rev (hop rev x j) k = hop rev x (j+k) := by
  cases rev <;> simp [hop,add_assoc,add_comm]

theorem sweep_pow (rev : Bool) (j : ℕ) (f : Cube L → ℝ) (x : Cube L) :
    (sweep L rev ^ j) f x = f (hop rev x j) := by
  induction j generalizing f with
  | zero => simp [hop]
  | succ j ih =>
    rw [pow_succ,mul_apply_eq_comp,ih,← hop_add]
    rfl

theorem sweep_comm (L : ℕ+) : Commute (sweep L false) (sweep L true) := by
  refine LinearMap.ext fun f => funext fun s => ?_
  change f (hop true (hop false s 1) 1) = f (hop false (hop true s 1) 1)
  simp [hop]

def advance (s : Cube L) (j : ℕ) : Cube L := (s.1 + ↑(2*j),s.2)

theorem sweep_both (j : ℕ) (f : Cube L → ℝ) (x : Cube L) :
    ((sweep L false * sweep L true) ^ j) f x = f (advance x j) := by
  rw [(sweep_comm L).mul_pow,mul_apply_eq_comp,sweep_pow,sweep_pow]
  simp [hop,advance,two_mul,add_assoc]

def component (i : Fin N) (σ : Cube L → Spin N) (x : Cube L) := (σ x).val i

def temporal (i : Fin N) (k : ℕ) (x : Cube L) (σ : Cube L → Spin N) : ℝ :=
  ∑ j : Fin (k+1), coeff k j * component i σ (advance x j.val)

theorem diagonal_difference (i : Fin N) (rev : Bool) (k : ℕ) (x : Cube L) (σ : Cube L → Spin N) :
    ((sweep L rev - 1)^k) (component i σ) x = delta rev x k i σ := by
  rw [alternating]
  simp only [sweep_pow,delta,component]

def part (i : Fin N) (k : ℕ) (j : Fin (k+1)) (x : Cube L) (σ : Cube L → Spin N) : ℝ :=
  ((sweep L false ^ (k-j.val) *
    ((sweep L false - 1)^j.val * (sweep L true - 1)^(k-j.val))) (component i σ)) x

theorem temporal_sum (i : Fin N) (k : ℕ) (x : Cube L) (σ : Cube L → Spin N) :
    temporal i k x σ = ∑ j : Fin (k+1), (k.choose j.val:ℝ) * part i k j x σ := by
  have h := split_power (sweep_comm L) k (component i σ) x
  rw [alternating] at h
  simpa only [sweep_both,temporal,part] using h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
