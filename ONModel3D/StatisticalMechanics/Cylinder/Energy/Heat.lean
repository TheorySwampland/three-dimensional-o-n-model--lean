module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Sum
public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Result

/-! Absolute convergence of each model heat trace. The same positive
majorant works for every internal type and every momentum selector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Real Filter

variable {N d : ℕ+} {R : Action N d} {r : ℕ}

def term (R : Action N d) (r : ℕ) (a : Occupation) : ℝ :=
  (multiplicity R a : ℝ) * Real.exp (-(r : ℝ) * frequency a)

def heat (R : Action N d) (p : Option Momentum) (r : ℕ) :=
  ∑' a : {a : Occupation // MatchesMomentum p a}, term R r a.val

def majorant (N : ℕ+) (a : Occupation) := envelope N.val a * Real.exp (-frequency a)

theorem term_nonneg (R : Action N d) (r : ℕ) (a : Occupation) : 0 ≤ term R r a :=
  mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

theorem majorant_nonneg (N : ℕ+) (a : Occupation) : 0 ≤ majorant N a :=
  mul_nonneg (envelope_nonneg _ _) (Real.exp_pos _).le

theorem majorant_summable (N : ℕ+) : Summable (majorant N) := by
  unfold majorant
  simpa only [Nat.cast_one, neg_one_mul] using summable N.val Nat.one_pos

theorem term_le (hR : IsType R) (hr : 0 < r) (a : Occupation) :
    term R r a ≤ majorant N a := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  refine mul_le_mul (Restriction.envelope hR a) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (envelope_nonneg _ _)
  rw [neg_mul]
  exact neg_le_neg (le_mul_of_one_le_left (frequency_nonneg a) hr')

theorem term_summable (hR : IsType R) (hr : 0 < r) : Summable (term R r) :=
  (majorant_summable N).of_nonneg_of_le (term_nonneg R r) (term_le hR hr)

theorem heat_sum (hR : IsType R) (p : Option Momentum) (hr : 0 < r) :
    HasSum (fun a : {a : Occupation // MatchesMomentum p a} =>
      (multiplicity R a.val : ℝ) * Real.exp (-(r : ℝ) * frequency a.val)) (heat R p r) :=
  ((term_summable hR hr).subtype (MatchesMomentum p)).hasSum

theorem heat_bound (hR : IsType R) (p : Option Momentum) (hr : 0 < r) :
    heat R p r ≤ ∑' a, majorant N a := by
  have ht := term_summable hR hr
  exact (ht.tsum_subtype_le _ {a | MatchesMomentum p a} (term_nonneg R r)).trans
    (ht.tsum_le_tsum (term_le hR hr) (majorant_summable N))

theorem uniform (N : ℕ+) (D : ℝ) : ∃ M : ℝ, Uniformly N D (fun _ _ R _ p =>
    (∑' a : {a : Occupation // MatchesMomentum p a},
      (multiplicity R a.val : ℝ) * Real.exp (-frequency a.val)) ≤ M) := by
  refine ⟨∑' a, majorant N a, Eventually.of_forall fun L _ d R hR _ _ _ p _ => ?_⟩
  simpa only [heat,term,Nat.cast_one,neg_one_mul] using heat_bound hR p Nat.one_pos

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
