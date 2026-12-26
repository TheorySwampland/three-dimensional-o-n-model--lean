module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Definition

/-! Continuous dependence on all angular couplings and biases at once.
On a bounded set of directed rates, nonnegative constant rates dominate
the series with any of the required count insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

open PhaseDiagram
open Five.Angular (Flow atom character)
open XY.Current (sector weight)

variable [Fintype E]

omit [Fintype E] in
theorem uniform_rate (E : Type) (r : ℝ) :
    Five.Angular.rate (fun _ : E => 2*r) 0 = fun _ => r := by
  funext a
  simp only [Five.Angular.rate, Five.Angular.bias, Pi.zero_apply, neg_zero, ite_self,
    Real.exp_zero, mul_one]
  ring

theorem continuous_sector (u v : E → V) (m : Flow E) :
    Continuous (fun a : E × Bool → ℝ => sector (character u v) a 1 m) := by
  classical
  simp only [sector]
  split
  · unfold XY.Current.weight
    fun_prop
  · exact continuous_const

theorem sector_le (u v : E → V) (m : Flow E) (a : E × Bool → ℝ) {r : ℝ} (ha : ‖a‖ ≤ r) :
    ‖sector (character u v) a 1 m‖ ≤ atom u v (fun _ => 2*r) 0 m := by
  classical
  rw [atom, uniform_rate]
  simp only [sector]
  split
  · rw [XY.Current.weight, XY.Current.weight, Real.norm_eq_abs, abs_prod]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m i).factorial)]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm a i).trans ha) _) (Nat.cast_nonneg _)
  · rw [norm_zero]

variable [Fintype V] [DecidableEq V] {u v : E → V} {f : Flow E → ℝ}

def Admissible (u v : E → V) (f : Flow E → ℝ) : Prop :=
  ∀ J : E → ℝ, (∀ e, 0 ≤ J e) → Arrow.moment u v J 0 f

theorem Admissible.series (hf : Admissible u v f) :
    Continuous (fun a : E × Bool → ℝ => ∑' m, sector (character u v) a 1 m * f m) := by
  refine Five.Angular.continuous_series (f := fun m a => sector (character u v) a 1 m * f m)
    (fun m => (continuous_sector u v m).mul continuous_const) fun r hr => ?_
  let J := fun _ : E => 2*r
  have hJ : ∀ e, 0 ≤ J e := fun _ => by unfold J; positivity
  refine ⟨_, ((hf J hJ).atom_sum hJ).summable.norm, fun m a ha => ?_⟩
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Arrow.atom_nonneg u v hJ _ _)]
  exact mul_le_mul_of_nonneg_right (sector_le u v m a ha) (norm_nonneg _)

omit [Fintype E] in
theorem continuous_rate (E : Type) :
    Continuous (fun p : (E → ℝ) × (E → ℝ) => Five.Angular.rate p.1 p.2) := by
  refine continuous_pi fun a => ?_
  simp only [Five.Angular.rate, Five.Angular.bias]
  split <;> fun_prop

theorem Admissible.continuous (hf : Admissible u v f) :
    Continuous (fun p : (E → ℝ) × (E → ℝ) => ∑' m, atom u v p.1 p.2 m * f m) :=
  hf.series.comp (continuous_rate E)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
