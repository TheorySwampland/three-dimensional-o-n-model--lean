module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius.Sweep
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Action
import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Neighbor
import Mathlib.Tactic

/-! In a finite interior the magnetization at a vertex is paid for by
the field or by one route to the shell. The cost depends only on the
interior cardinality and the row sum of the interaction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius

open Finset Sign FixedCenter.Large

variable {I : Type} [DecidableEq I] [Fintype I] {A : I → I → ℝ}
    {E : I → I → Prop} {U T : Finset I} {h b D β : ℝ} {x : I → ℝ} {i : I} {H : ℕ}

theorem Region.upper (g : Region A E U T h x D) (hu : U.card ≤ H)
    (hi : i ∈ U) (hc : Covers E U T h x i b) :
    m A (fun _ => h) x i ≤ Real.exp (rate D * H) * b := by
  have hn := g.envelope i hi b hc 1 (by simp)
  simp only [vary_one,Nat.cast_zero,zero_add,one_mul,Wick.size,Pi.one_apply,abs_one,
    sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] at hn
  rw [m,div_le_iff₀ (mass_pos _),mul_assoc, mul_comm (Real.exp _)]
  exact hn.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) g.rate_pos.le))
    (mul_nonneg (g.field.le.trans hc.1) (mass_pos _).le))

/-- The set of step origins is contained in the interior. The terminal
vertex belongs to the given shell and is not charged an amplitude. -/
theorem upper (hβ : 0 < β) (H : ℕ) :
    ∃ C > (0:ℝ), ∀ {I : Type} [AddCommGroup I] [Fintype I] [DecidableEq I]
      (p : Site →+ I) (E : I → I → Prop), (∀ i k, 0 < interaction β p i k → E i k) →
      ∀ (U T : Finset I), U.card ≤ H → (∀ i ∈ U, ∀ k, E i k → k ∈ U ∨ k ∈ T) →
      ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (x : I → ℝ), (∀ k, |x k| ≤ 1) → ∀ i ∈ U,
        m (interaction β p) (fun _ => h) x i ≤ C * h ∨
          ∃ y ∈ T, ∃ V ⊆ U, Sign.Route E i y V ∧
            m (interaction β p) (fun _ => h) x i ≤ C * (h + Sign.weight x V) := by
  refine ⟨Real.exp (rate (6*β) * H),Real.exp_pos _,?_⟩
  intro I _ _ _ p E hedge U T hu hgate h hh _ x hx i hi
  have g : Region (interaction β p) E U T h x (6*β) :=
    ⟨interaction_symm β p,interaction_nonneg hβ.le p,hedge,
      fun j => (Conditional.interaction_sum β p j).le,by positivity,hgate,hh,hx⟩
  rcases maximum E U T h x i with hc | ⟨y,hy,V,hv,q,hc⟩
  · exact Or.inl (g.upper hu hi hc)
  exact Or.inr ⟨y,hy,V,hv,q,(g.upper hu hi hc).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hh.le) (Real.exp_pos _).le)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius
end
