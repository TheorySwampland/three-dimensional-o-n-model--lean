module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Assign.Block

/-! Both leading symmetric legs contribute unit coefficients. For two
antisymmetric legs the two factors of the imaginary unit give a minus
sign when the assignments agree. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe

open NonGaussian.Bridge
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)
    (v : I → ℝ) (p n : List I) (x y : I)

private theorem observed_pair (c : Bool) (C : Bool → Bool → ℝ)
    (h : ∀ s : Sample I, folded s (c,x) * folded s (c,y) =
      ∑ a, ∑ b, (C a b : ℂ) * ([(a,x),(b,y)].map (spin s)).prod) :
    observed g v ((c,x)::(c,y)::p.map (Prod.mk true)) (n.map (Prod.mk true)) =
      ∑ a, ∑ b, ∑ σ, ∑ τ, C a b *
        physical g v ((a,x)::(b,y)::assign p σ) (assign n τ) := by
  let F (a b : Bool) (s : Sample I) :=
    (([(a,x),(b,y)].map (spin s)).prod * ((p.map (Prod.mk true)).map (folded s)).prod *
      conj ((n.map (Prod.mk true)).map (folded s)).prod).re * tilt v s * C a b
  have hc (a b) : Continuous (F a b) := by
    unfold F
    simp only [word_assign, Finset.sum_mul]
    exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      ((continuous_word continuous_spin _ _).mul (continuous_tilt v)).mul continuous_const
  have he (s : Sample I) :
      word (folded s) ((c,x)::(c,y)::p.map (Prod.mk true)) (n.map (Prod.mk true)) * tilt v s =
        ∑ a, ∑ b, F a b s := by
    simp only [word, List.map_cons, List.prod_cons]
    rw [← mul_assoc (folded s (c,x)) (folded s (c,y)), h]
    simp only [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc (C a b : ℂ), mul_assoc (C a b : ℂ), Complex.re_ofReal_mul]
    unfold F
    ac_rfl
  simp only [observed, he]
  rw [mean_sum g F hc]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simpa only [insert_const, insert_one, List.cons_append, List.nil_append] using
    prefix_eq g v p n [(a,x),(b,y)] (F := fun _ => C a b) continuous_const

theorem observed_false_pair :
    observed g v ((false,x)::(false,y)::p.map (Prod.mk true)) (n.map (Prod.mk true)) =
      ∑ a : Bool, ∑ b : Bool, ∑ σ, ∑ τ, (if a = b then (-1 : ℝ) else 1) *
        physical g v ((a,x)::(b,y)::assign p σ) (assign n τ) := by
  refine observed_pair g v p n x y false (fun a b => if a = b then -1 else 1) ?_
  intro s
  simp [folded, spin]
  rw [mul_mul_mul_comm, Complex.I_mul_I]
  ring

theorem observed_true_pair :
    observed g v ((true,x)::(true,y)::p.map (Prod.mk true)) (n.map (Prod.mk true)) =
      ∑ a : Bool, ∑ b : Bool, ∑ σ, ∑ τ,
        physical g v ((a,x)::(b,y)::assign p σ) (assign n τ) := by
  have he (s : Sample I) : folded s (true,x) * folded s (true,y) =
      ∑ a, ∑ b, ((1 : ℝ) : ℂ) * ([(a,x),(b,y)].map (spin s)).prod := by
    simp [folded, spin]
    ring
  simpa only [one_mul] using observed_pair g v p n x y true (fun _ _ => 1) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe
