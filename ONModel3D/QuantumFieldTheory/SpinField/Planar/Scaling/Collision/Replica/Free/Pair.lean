module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Expansion.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Limit

/-! Signed vertical fields preserve folded positivity in the free state.
The two leading folded legs can also be expanded for an arbitrary state.
The sign of the antisymmetric pair records whether their layers agree. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open Filter NonGaussian
open Probe (assign)
open scoped ComplexConjugate

theorem observed_nonneg {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    (v : Dose) (p n : Legs) : 0 ≤ observed ν v p n :=
  ge_of_tendsto (tendsto_observed hν v p n)
    (Eventually.of_forall fun _ => Replica.observed_nonneg ..)

private theorem pair_re (s : Sample Site) (c : Bool) (x y : Site) (z : ℂ) :
    (folded s (c,x) * folded s (c,y) * z).re =
      ∑ a : Bool, ∑ b : Bool, (spin s (a,x) * spin s (b,y) * z).re *
        (if c then 1 else if a = b then (-1 : ℝ) else 1) := by
  cases c
  · rw [folded, folded, mul_mul_mul_comm, Complex.I_mul_I]
    simp [spin, sub_mul, mul_sub]
    ring
  · simp [folded, spin, add_mul, mul_add]
    ring

variable (ν : State) (v : Dose) (p n : List Site) (x y : Site)

private theorem observed_pair (c : Bool) :
    observed ν v ((c,x)::(c,y)::p.map (Prod.mk true)) (n.map (Prod.mk true)) =
      ∑ a : Bool, ∑ b : Bool, ∑ σ, ∑ τ, (if c then 1 else if a = b then (-1 : ℝ) else 1) *
        physical ν v ((a,x)::(b,y)::assign p σ) (assign n τ) := by
  let C (a b : Bool) := if c then 1 else if a = b then (-1 : ℝ) else 1
  let F (a b : Bool) (s : Sample Site) :=
    (([(a,x),(b,y)].map (spin s)).prod * ((p.map (Prod.mk true)).map (folded s)).prod *
      conj ((n.map (Prod.mk true)).map (folded s)).prod).re * tilt v s * C a b
  have hc (a b) : Continuous (F a b) := by
    unfold F
    simp only [Probe.word_assign, Finset.sum_mul]
    exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      ((continuous_word continuous_spin _ _).mul (continuous_tilt v)).mul continuous_const
  have he (s : Sample Site) :
      word (folded s) ((c,x)::(c,y)::p.map (Prod.mk true)) (n.map (Prod.mk true)) * tilt v s =
        ∑ a, ∑ b, F a b s := by
    simp only [word, List.map_cons, List.prod_cons]
    rw [← mul_assoc (folded s (c,x)), mul_assoc (folded s (c,x) * _), pair_re]
    simp only [Finset.sum_mul, F, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_right_comm, mul_assoc (spin s (a,x) * _)]
  simp only [observed, he]
  rw [mean_finsetSum ν Finset.univ (fun a s => ∑ b, F a b s)
    (fun a _ => continuous_finsetSum _ fun b _ => hc a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mean_finsetSum ν Finset.univ (F a) (fun b _ => hc a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simpa only [insert_const, insert_one, List.cons_append, List.nil_append] using
    prefix_eq ν v p n [(a,x),(b,y)] (F := fun _ => C a b) continuous_const

theorem observed_false_pair :
    observed ν v ((false,x)::(false,y)::p.map (Prod.mk true)) (n.map (Prod.mk true)) =
      ∑ a : Bool, ∑ b : Bool, ∑ σ, ∑ τ, (if a = b then (-1 : ℝ) else 1) *
        physical ν v ((a,x)::(b,y)::assign p σ) (assign n τ) :=
  observed_pair ν v p n x y false

theorem observed_true_pair :
    observed ν v ((true,x)::(true,y)::p.map (Prod.mk true)) (n.map (Prod.mk true)) =
      ∑ a : Bool, ∑ b : Bool, ∑ σ, ∑ τ,
        physical ν v ((a,x)::(b,y)::assign p σ) (assign n τ) := by
  simpa only [↓reduceIte, one_mul] using observed_pair ν v p n x y true

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
