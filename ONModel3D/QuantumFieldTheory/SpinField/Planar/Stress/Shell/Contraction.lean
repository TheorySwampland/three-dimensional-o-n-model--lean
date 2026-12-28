module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Bound

/-!
# The plane norm is controlled by the radial norm

After reflecting across the plane and inverting, all iterates stay in
the half-radius ball. Positivity applied to a word minus its nth iterate
gives 2f(n) ≤ f(0) + f(2n). The bound on the mixed pairing f is uniform
in n, so its supremum is attained in value already at n = 0.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction Stress.Geometry QFTInfra.CFT Insertion.Radial
open QFTInfra.Field.CorrelationFunction

namespace Plane

variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {z : Spacing → Spacing} {K : Kernel 2} {Δ B : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}

def form (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (a b : ι → Atom) : ℝ :=
  ∑ i, ∑ j, bracket G Δ (a i) (b j)

theorem form_comm (hc : G.IsConformal (fun _ => Δ)) (a b : ι → Atom) :
    form G Δ a b = form G Δ b a := by
  rw [form, form, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => bracket_comm hc _ _

theorem form_sub (hc : G.IsConformal (fun _ => Δ)) (a b : ι → Atom) :
    2 * form G Δ a b ≤ form G Δ a a + form G Δ b b := by
  let v : ι ⊕ ι → Word := Sum.elim (fun i => (a i).magnetic) (fun i => (b i).magnetic)
  let c : ι ⊕ ι → ℝ := Sum.elim (fun i => (a i).coeff) (fun i => -(b i).coeff)
  have h := pairing_nonneg hc v c
  simp only [v, c, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul, mul_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib] at h
  change 0 ≤ form G Δ a a + -form G Δ b a + -(form G Δ a b + -form G Δ b b) at h
  rw [form_comm hc b a] at h
  linarith

def push (Δ : ℝ) (a : ι → Atom) : ι → Atom := fun i => (a i).push Δ

theorem form_push (hc : G.IsConformal (fun _ => Δ)) (a b : ι → Atom) :
    form G Δ (push Δ a) b = form G Δ a (push Δ b) :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => bracket_push hc _ _

theorem form_step (hc : G.IsConformal (fun _ => Δ)) (a b : ι → Atom) (n : ℕ) :
    form G Δ ((push Δ)^[n] a) b = form G Δ a ((push Δ)^[n] b) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', form_push hc, ih, ← Function.iterate_succ_apply]

omit [Fintype ι] in
theorem iterate_cost (hΔ : 0 ≤ Δ) (a : ι → Atom) (n : ℕ) (i : ι) :
    ((push Δ)^[n] a i).cost Δ ≤ (a i).cost Δ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (((push Δ)^[n] a i).push_cost Δ hΔ).trans ih

theorem form_bound_of_four (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : MatchesFour G K)
    (a : ι → Atom) (n : ℕ) :
    form G Δ a ((push Δ)^[n] a) ≤
      ∑ i, ∑ j, (a i).outerCost Δ * (a j).cost Δ := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact (le_abs_self _).trans ((bracket_bound_of_four hν hS h hm _ _).trans
    (mul_le_mul_of_nonneg_left (iterate_cost (one_half_pos.trans h.lower).le a n j)
      ((a i).outerCost_nonneg _)))

theorem form_bound (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (a : ι → Atom) (n : ℕ) :
    form G Δ a ((push Δ)^[n] a) ≤
      ∑ i, ∑ j, (a i).outerCost Δ * (a j).cost Δ :=
  form_bound_of_four hν hS h (ht.magnetization 4) a n

/-- Doubling the index repeatedly cannot increase the supremum. -/
theorem first_le_initial {f : ℕ → ℝ} (hb : BddAbove (Set.range f))
    (hd : ∀ n : ℕ, 2 * f n ≤ f 0 + f (n + n)) : f 1 ≤ f 0 := by
  let s := sSup (Set.range f)
  have hm (n : ℕ) : f n ≤ s := le_csSup hb (Set.mem_range_self n)
  have hs : s ≤ (f 0 + s) / 2 := by
    refine csSup_le (Set.range_nonempty f) (Set.forall_mem_range.mpr fun n => ?_)
    linarith only [hd n, hm (n+n)]
  exact (hm 1).trans (show s ≤ f 0 by linarith)

/-- The plane pairing of the packet is bounded by its radial square.
This comparison requires no uniform ordinary L² bound on point fields. -/
theorem contract_of_four (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : G.IsConformal (fun _ => Δ)) (hm : MatchesFour G K)
    (a : ι → Atom) : form G Δ (push Δ a) a ≤ form G Δ a a := by
  let f (n : ℕ) := form G Δ a ((push Δ)^[n] a)
  have hb : BddAbove (Set.range f) :=
    ⟨_, Set.forall_mem_range.mpr (form_bound_of_four hν hS h hm a)⟩
  have hd (n : ℕ) : 2 * f n ≤ f 0 + f (n + n) := by
    have he := form_sub hc a ((push Δ)^[n] a)
    rw [form_step hc, ← Function.iterate_add_apply] at he
    exact he
  rw [form_comm hc]
  exact first_le_initial hb hd

theorem contract (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (a : ι → Atom) : form G Δ (push Δ a) a ≤ form G Δ a a :=
  contract_of_four hν hS h ht.conformal (ht.magnetization 4) a

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
