module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Unit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum a price over all radii above a common lower cutoff. The
estimate keeps an exponential factor in that cutoff, uniformly in
the outermost panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual

open Finset Reference
open Reverse (Test Row normAt lift lift_lift mass later_price)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n M s k a : ℕ} {B c ρ : ℝ} {q : Letters A} {F : Row A s}

theorem tail (hp : Priced q k a B F) (hB : 0 ≤ B) (hc : 0 < c) (hρ : 2*c ≤ ρ)
    (hn : n ≤ M) (hs : M ≤ s) (u : ∀ j, n ≤ j → Test A j)
    (hu : ∀ j, M ≤ j → j < s → ∀ h : n ≤ j,
      normAt q k (u (j+1) (Nat.le_succ_of_le h) - lift (Nat.le_succ j) (u j h)) ≤ exp (-(ρ*j))) :
    |F (u s (hn.trans hs)) - F (lift hs (u M hn))| ≤
      B*(2^a*mass a c*exp (-(c*M))) := by
  have he (l : ℕ) (hl : M ≤ l) (hl' : l ≤ s) :
      |F (lift hl' (u l (hn.trans hl))) - F (lift hs (u M hn))| ≤
        B*∑ j ∈ Ico M l, (1+((j+1:ℕ):ℝ))^a*exp (-(ρ*j)) := by
    induction l, hl using Nat.le_induction with
    | base => rw [Ico_self,sum_empty,mul_zero,sub_self,abs_zero]
    | succ l hl ih =>
      have hr := Nat.le_of_succ_le hl'
      have hd := (hp _ hl' (u (l+1) (hn.trans (Nat.le_succ_of_le hl)) -
        lift (Nat.le_succ l) (u l (hn.trans hl)))).trans
        (mul_le_mul_of_nonneg_left (hu l hl hl' (hn.trans hl)) (by positivity))
      rw [map_sub,lift_lift,map_sub,mul_assoc] at hd
      rw [sum_Ico_succ_top hl,mul_add,add_comm (B*_)]
      exact (abs_sub_le _ (F (lift hr (u l (hn.trans hl)))) _).trans (add_le_add hd (ih hr))
  exact (he s hs le_rfl).trans (mul_le_mul_of_nonneg_left (later_price hc hρ a le_rfl) hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual
end
