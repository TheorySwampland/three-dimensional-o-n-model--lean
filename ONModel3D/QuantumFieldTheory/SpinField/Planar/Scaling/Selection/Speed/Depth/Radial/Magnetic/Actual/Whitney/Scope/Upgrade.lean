module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Upgrade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover an estimate on the complete panel. A fixed polynomial handles the remaining large tests, and truncation upgrades bounded tests to the full dual norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope

open Filter Asymptotics Finset Real
open Meet (PositiveScale window)
open Meet.Green (Slow rate_pos rate_small)
open Meet.Taylor (slow_add slow_const slow_pow slow_of_poly)
open scoped Classical Topology

variable {I : Type} {l : Filter I} {y f g : I → ℝ} {r s : I → ℕ}
    {δ C : ℝ} {k a b : ℕ}

open Reference
open Reverse (Test Cost lift)
open Update.Clip (Small)

theorem wide (hy : 0 < C) (hy' : C ≤ 1) (hb : (k:ℝ) ≤ δ*b) (h : C^(-δ) ≤ (a:ℝ)) :
    1 ≤ C^k*(1+a)^b := by
  have he : (C^k)⁻¹ ≤ (C^(-δ))^b := by
    rw [← Real.rpow_mul_natCast hy.le,← Real.rpow_natCast,← Real.rpow_neg hy.le,neg_mul]
    exact Real.rpow_le_rpow_of_exponent_ge hy hy' (neg_le_neg hb)
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ (pow_pos hy _)).mp
    (he.trans (pow_le_pow_left₀ (by positivity) (h.trans (le_add_of_nonneg_left zero_le_one)) b))

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : I → Letters A} {S : I → ℕ} {F : ∀ i, Reverse.Row A (S i)} {d : ℕ}

def Local {s : ℕ} (F : Reverse.Row A s) (n : ℕ) (D : ℝ) : Prop :=
  ∀ hn : n ≤ s, ∀ f : Reverse.Test A n, (∀ x, |f x| ≤ 1) →
    |F (Reverse.lift (A := A) hn f)| ≤ D

def Checks (hy : PositiveScale l y) (S : I → ℕ) (F : ∀ i, Reverse.Row A (S i)) (d : ℕ) : Prop :=
  ∀ᶠ i : I × ℕ in tests hy, Local (F i.1) i.2 (y i.1 ^ d)

theorem polynomial (hy : PositiveScale l y) (hC : 0 ≤ C)
    (h : ∀ᶠ i in l, Cost (p i) k a C (F i)) (hb : Checks hy S F (d+1)) :
    ∃ b : ℕ, ∀ᶠ i in l, Small (F i) b (y i^d) := by
  obtain ⟨τ,hτ,hf⟩ := tested.mp hb
  obtain ⟨b,hb⟩ := exists_nat_gt (((d+1:ℕ):ℝ)/τ)
  have hb' : ((d+1:ℕ):ℝ) ≤ τ*b := by
    rw [mul_comm τ]
    exact ((div_lt_iff₀ hτ).mp hb).le
  refine ⟨b+a,?_⟩
  filter_upwards [h,hf,hy.pos,hy.zero.eventually_le_const one_pos,
    Residual.absorb_nat hy (Nat.lt_succ_self d) C] with i hi hg hp hu hc n hn f he
  rcases le_total (n:ℝ) (y i^(-τ)) with h₀ | h₀
  · exact (hg n h₀ hn f he).trans ((pow_le_pow_of_le_one hp.le hu (Nat.le_succ _)).trans
      (le_mul_of_one_le_right (pow_nonneg hp.le _)
        (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))))
  refine Update.Clip.wide hC hi hn f he b ?_
  refine (le_mul_of_one_le_right hC (wide hp hu hb' h₀)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem upgrade (hy : PositiveScale l y) (hp : ∀ i S x, 0 < entries (p i) S x)
    (hk : 0 < k) (hC : 0 ≤ C) (h : ∀ᶠ i in l, Cost (p i) k a C (F i))
    (hb : Checks hy S F (2*(d+1)+1)) :
    ∃ b : ℕ, ∀ᶠ i in l, Cost (p i) (2*k) b (y i^d) (F i) := by
  obtain ⟨b,hb⟩ := polynomial hy hC h hb
  refine ⟨max a b,?_⟩
  filter_upwards [h,hb,hy.pos,Residual.absorb_nat hy (Nat.lt_succ_self d) (C+1)]
    with i hi hv ht hh
  have he := Update.Clip.upgrade (hp i) hk hC (pow_nonneg ht.le _) (pow_pos ht (d+1)) hi hv
  rw [mul_comm 2 (d+1),pow_mul,sq,mul_div_cancel_right₀ (y i^(d+1)) (pow_ne_zero (d+1) ht.ne')] at he
  exact he.mono (by positivity) le_rfl le_rfl ((by ring : C*y i^(d+1)+y i^(d+1) =
    (C+1)*y i^(d+1)).trans_le hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope
end
