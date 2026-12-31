module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Continuous
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact.Equal
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Bias
import ONModel3D.StatisticalMechanics.LeeYang.Profile
import Mathlib.Tactic.Ring

/-! On the connected flags the signed product equals its absolute value.
If each flag has a nonnegative signed mean, dropping the restriction
to connected flags bounds the amplitude-weighted connection by the
unconditional two-point function. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Inside

open LeeYang (mean continuous_bias)
open ShortArm.Flag (bonds conn axis axis_of_mem test)
open FixedCenter.Large.Window (mean_sum)

variable {I : Type} [Fintype I] {N : ℕ+} {β : ℝ} {Λ : Finset Site}
  {H : (I → Spin N) → ℝ}

open Classical in
theorem compare (hβ : 0 ≤ β) (hH : Continuous H) (a : Fin N)
    (p : ↥Λ → I) (x y : ↥Λ)
    (h : ∀ A ∈ (bonds Λ).powerset, 0 ≤ mean H (fun σ =>
      Flag.weight β (bonds Λ) (axis a (σ ∘ p)) A * (σ (p x)).val a * (σ (p y)).val a)) :
    mean H (fun σ => |axis a (σ ∘ p) x.val| * |axis a (σ ∘ p) y.val| *
      test β a Λ (fun A => if conn A x.val y.val then 1 else 0) (σ ∘ p)) ≤
      Wire.pair H a (p x) (p y) := by
  let V (A : Finset Flag.Bond) (σ : I → Spin N) :=
    Flag.weight β (bonds Λ) (axis a (σ ∘ p)) A * (σ (p x)).val a * (σ (p y)).val a
  have hp : Continuous (fun σ : I → Spin N => σ ∘ p) :=
    continuous_pi fun i => continuous_apply (p i)
  have hv (A) : Continuous (V A) :=
    (((Flag.continuous_weight β a Λ A).comp hp).mul (continuous_bias (p x) a)).mul
      (continuous_bias (p y) a)
  let B := (bonds Λ).powerset
  let C := B.filter fun A => conn A x.val y.val
  have he (σ : I → Spin N) :
      |axis a (σ ∘ p) x.val| * |axis a (σ ∘ p) y.val| *
        test β a Λ (fun A => if conn A x.val y.val then 1 else 0) (σ ∘ p) =
        ∑ A ∈ C, V A σ := by
    rw [test, Flag.draw, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A hA => ?_
    by_cases hc : conn A x.val y.val
    · rw [ite_eq_left hc, ite_eq_left hc, mul_one]
      unfold V
      by_cases hw : Flag.weight β (bonds Λ) (axis a (σ ∘ p)) A = 0
      · rw [hw, mul_zero, zero_mul, zero_mul]
      rw [Contact.conn_eq hβ (Finset.mem_powerset.mp hA) hw hc,
        axis_of_mem a (σ ∘ p) x.property, axis_of_mem a (σ ∘ p) y.property]
      simp only [Function.comp_apply, Subtype.coe_eta]
      ring
    rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero]
  have hu (σ : I → Spin N) : (σ (p x)).val a * (σ (p y)).val a = ∑ A ∈ B, V A σ := by
    simp only [B, V, ← Finset.sum_mul, Flag.weight_sum, one_mul]
  simp_rw [he, Wire.pair, hu]
  rw [mean_sum hH C V hv, mean_sum hH B V hv]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun A hA _ => h A hA

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Inside
