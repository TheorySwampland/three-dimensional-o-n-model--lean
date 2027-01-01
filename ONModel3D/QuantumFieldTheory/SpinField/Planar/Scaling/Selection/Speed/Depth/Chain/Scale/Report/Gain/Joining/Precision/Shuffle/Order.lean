module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Successor

/-! The insertion count splits by Pascal's identity and cancels the global factorial exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle

open Finset
open Acceleration.Start (Operation)
variable {G : Type} [AddCommMonoid G] [Module ℝ G]

def weave (n : ℕ) (F : ℕ → ℕ → G) :=
  splitAt n (fun i j => (n.choose i:ℝ) • F i j)

theorem step (n : ℕ) (F : ℕ → ℕ → G) :
    weave (n+1) F = weave n (fun i j => F (i+1) j + F i (j+1)) := by
  have h := successor n (fun i j => ((n+1).choose i:ℝ) • F i j)
    (fun i j => (n.choose i:ℝ) • F (i+1) j)
    (fun i j => (n.choose i:ℝ) • F i (j+1))
  refine Eq.trans (h (by rw [Nat.choose_self,Nat.choose_self]) (by simp) ?_)
    (congr fun i j _ => (smul_add _ _ _).symm)
  intro i j _
  rw [← add_smul,← Nat.cast_add,Nat.choose_succ_succ]

theorem weight (n i : ℕ) (hi : i ≤ n) :
    ((-1:ℝ)^n / n.factorial) * (n.choose i:ℝ) =
      ((-1:ℝ)^i / i.factorial) * ((-1:ℝ)^(n-i) / (n-i).factorial) := by
  have hh : (n.choose i:ℝ) * (i.factorial:ℝ) * ((n-i).factorial:ℝ) = n.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  rw [div_mul_eq_mul_div,div_mul_div_comm,← pow_add,Nat.add_sub_of_le hi]
  rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc _ _ (_ * _),
    ← mul_assoc (n.choose i:ℝ),hh]

theorem normalize (n : ℕ) (F : ℕ → ℕ → G) :
    ((-1:ℝ)^n / n.factorial) • weave n F = splitAt n (fun i j =>
      (((-1:ℝ)^i / i.factorial) * ((-1:ℝ)^j / j.factorial)) • F i j) := by
  unfold weave splitAt
  rw [smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [smul_smul,weight n i (Nat.le_of_lt_succ (mem_range.mp hi))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end
