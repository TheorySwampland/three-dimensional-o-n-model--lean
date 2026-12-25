module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.JointTaylor

/-! The mixed derivatives at zero as tables, and their convergence from the polynomials
truncated in both sign groups to the exponential mean, continuity/cone-source.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source

open Filter
open scoped Topology ComplexConjugate
open Product

variable {I E A B : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype B] [DecidableEq A]
  [DecidableEq B] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ} {f : A → I → ℝ} {g : B → I → ℝ}

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- The windows of the positive labels of a list. -/
def positives (f : A → I → ℝ) : List (A ⊕ B) → Multiset (I → ℝ)
  | [] => 0
  | .inl a :: l => f a ::ₘ positives f l
  | .inr _ :: l => positives f l

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- The windows of the negative labels of a list. -/
def negatives (g : B → I → ℝ) : List (A ⊕ B) → Multiset (I → ℝ)
  | [] => 0
  | .inl _ :: l => negatives g l
  | .inr b :: l => g b ::ₘ negatives g l

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem word_labels (l : List (A ⊕ B)) (σ : I → Spin N) :
    (l.map fun c => leg i j f g c σ).prod = labels i j (positives f l) (negatives g l) σ := by
  induction l with
  | nil => simp [labels, positives, negatives]
  | cons c l ih =>
    rcases c with a | b <;> rw [List.map_cons, List.prod_cons, ih] <;>
      simp only [labels, positives, negatives, leg, Sum.elim_inl, Sum.elim_inr, Multiset.map_cons,
        Multiset.prod_cons] <;> ring

/-- The mixed derivatives of the exponential mean at zero are tables. -/
theorem mixed_total_zero (hij : i ≠ j) (l : List (A ⊕ B)) :
    mixed l (total u v J i j f g) 0 = (table u v J i j (positives f l) (negatives g l) : ℂ) := by
  rw [mixed_total, ← average_labels hij]
  refine congrArg (average u v J) (funext fun σ => ?_)
  simp [full, word_labels]

/-- The mixed derivatives of the truncation at zero. -/
theorem mixed_joint_zero (hij : i ≠ j) (n : ℕ) (l : List (A ⊕ B)) :
    mixed l (joint u v J i j f g n) 0 =
      loss n l * (table u v J i j (positives f l) (negatives g l) : ℂ) := by
  rw [mixed_joint, ← average_labels hij]
  refine congrArg (loss n l * ·) (congrArg (average u v J) (funext fun σ => ?_))
  simp [cutoff, word_labels]

omit [Fintype A] [Fintype B] in
theorem tendsto_loss (l : List (A ⊕ B)) : Tendsto (fun n => loss n l) atTop (𝓝 1) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons c l ih =>
    have h1 : Tendsto (fun n : ℕ => ((n - l.count c : ℕ) / n : ℂ)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => 1 - (l.count c : ℂ) * ((n : ℂ))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul (l.count c : ℂ)
          |>.const_sub 1
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop (l.count c), eventually_gt_atTop 0] with n hn hn0
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
      rw [Nat.cast_sub hn]
      field_simp
    simpa only [loss, mul_one] using ih.mul h1

/-- All mixed derivatives at zero converge. -/
theorem tendsto_mixed (hij : i ≠ j) (l : List (A ⊕ B)) :
    Tendsto (fun n => mixed l (joint u v J i j f g n) 0) atTop
      (𝓝 (mixed l (total u v J i j f g) 0)) := by
  simp only [mixed_joint_zero hij, mixed_total_zero hij]
  simpa using (tendsto_loss l).mul_const
    (table u v J i j (positives f l) (negatives g l) : ℂ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source
end
