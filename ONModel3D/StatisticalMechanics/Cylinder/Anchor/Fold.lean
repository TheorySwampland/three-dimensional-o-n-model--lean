module

public import ONModel3D.StatisticalMechanics.Cylinder.Anchor.Spectator
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Integral
public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Definition
import Mathlib.Tactic

/-! Remove the two sets of coordinate signs from the torus law before
inserting the open-chain comparison. Both observables are unchanged by
these signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor

open Function MeasureTheory FixedCenter.Large FixedCenter.Four.Pair Stiffness
open Mark (vectors)
open LeeYang (prior)
open FixedCenter.Large.Sign (Blind flip flip_hidden flip_other energy integral_mul_average)

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {h : ℝ}
    {f g : (V → ℝ) → ℝ}

variable {N : ℕ+} {j k : Fin N}

omit [Fintype V] [DecidableEq V] in
theorem read_other (hjk : k ≠ j) (ε : V → ℤˣ) (σ : V → Spin N) :
    read k (flip j ε σ) = read k σ := funext fun _ => flip_other _ _ _ hjk

omit [Fintype V] [DecidableEq V] in
theorem square_flip (s : Finset V) (ε : V → ℤˣ) (σ : V → Spin N) :
    square s (read k (flip j ε σ)) = square s (read k σ) := by
  by_cases hk : k = j
  · subst k
    simp [square,read,pick,vectors,flip_hidden,mul_pow]
  rw [read_other hk]

theorem second_average (J : V → V → ℝ) (j : Fin N) (σ : V → Spin N) :
    FixedCenter.Large.Sign.average j (fun σ => Real.exp (energy J (read j σ))) σ =
      Wick.partition J (read j σ) := by
  have he (ε : V → ℤˣ) :
      read j (flip j ε σ) = FixedCenter.Large.Sign.switch ε (read j σ) :=
    funext fun i => flip_hidden ε σ i
  rw [FixedCenter.Large.Sign.partition_eq]
  simp only [FixedCenter.Large.Sign.average,FixedCenter.Large.Sign.mass,
    FixedCenter.Large.Sign.spread,he]

variable [AddCommGroup V] {β : ℝ} {p : Site →+ V}

theorem folded (hj : j ≠ 0) (β : ℝ) (p : Site →+ V) (h : ℝ) {F : (V → Spin N) → ℝ}
    (hF : Continuous F) (h₀ : Blind 0 F) (hj' : Blind j F) :
    let J := Sign.interaction β p
    (∫ σ, F σ ∂Ghost.law N β p h) =
      (∫ σ, F σ * (Sign.mass J (fun _ => h) (read 0 σ) *
        (Wick.partition J (read j σ) * Real.exp (other j (energy J) (vectors σ))))
        ∂prior V N) / LeeYang.partition (Sign.action (N := N) β p h) := by
  let J := Sign.interaction β p
  let G := fun σ => F σ * (Sign.mass J (fun _ => h) (read 0 σ) *
    Real.exp (other j (energy J) (vectors σ)))
  let Y := fun σ => Real.exp (energy J (read j σ))
  have hG : Continuous G := hF.mul ((Sign.continuous_mass.comp (continuous_read _)).mul
    (((smooth_other j (smooth_energy J)).continuous.comp Mark.continuous_vectors).rexp))
  have hY : Continuous Y := ((smooth_energy J).continuous.comp (continuous_read j)).rexp
  have hb : Blind j G := by
    intro ε σ
    simp only [G,hj' ε σ,read_other hj.symm,blind_other j (energy J) ε σ]
  have he (σ : V → Spin N) : Sign.remainder β p σ =
      energy J (read j σ) + other j (energy J) (vectors σ) := by
    exact (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)).symm
  rw [Sign.integral_action_eq,LeeYang.mean]
  refine congrArg (· / _) ?_
  rw [← integral_mul_average (F := fun σ => Real.exp (Sign.action β p h σ)) h₀ hF
    Sign.continuous_action.rexp]
  refine Eq.trans ?_ (Eq.trans (integral_mul_average hb hG hY).symm ?_)
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [Sign.average_exp,he,Real.exp_add]
    change F σ * (Sign.mass J (fun _ => h) (read 0 σ) *
      (Y σ * Real.exp (other j (energy J) (vectors σ)))) = G σ * Y σ
    unfold G
    ring
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only [Y]
    rw [second_average]
    unfold G J
    ring

theorem law_compare (hN : 2 ≤ N.val) (hj : j ≠ 0) (hβ : 0 ≤ β)
    (p : Site →+ V) (s : Finset V) (h t : ℝ) :
    (∫ σ, Real.exp (-t * ∑ i ∈ s, Sign.conduct β p h σ i i) ∂Ghost.law N β p h) ≤
    ∫ σ, Real.exp (-t * (square s (read 0 σ) - square s (read j σ))) ∂Ghost.law N β p h := by
  let F := fun σ : V → Spin N => Real.exp (-t * ∑ i ∈ s, Sign.conduct β p h σ i i)
  let G := fun σ : V → Spin N =>
    Real.exp (-t * (square s (read 0 σ) - square s (read j σ)))
  have hF : Continuous F :=
    (continuous_const.mul (continuous_finsetSum _ fun i _ => Sign.continuous_conduct i i)).rexp
  have hG : Continuous G := (continuous_const.mul
    ((((smooth_square _).continuous.comp (continuous_read _))).sub
      ((smooth_square _).continuous.comp (continuous_read _)))).rexp
  have h₁ : Blind 0 F := by
    intro ε σ
    simp only [F,Sign.blind_conduct _ _ ε σ]
  have h₂ : Blind j F := by
    intro ε σ
    change Real.exp (-t * diagonal (Sign.interaction β p) h s (read 0 (flip j ε σ))) = _
    rw [read_other hj.symm]
    rfl
  have h₃ (a) : Blind a G := by
    intro ε σ
    simp only [G,square_flip]
  rw [folded hj β p h hF h₁ h₂, folded hj β p h hG (h₃ 0) (h₃ j)]
  exact div_le_div_of_nonneg_right
    (prior_compare (Sign.interaction_symm β p) (Sign.interaction_nonneg hβ p) hN hj s h t)
    (LeeYang.partition_pos Sign.continuous_action).le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor
end
