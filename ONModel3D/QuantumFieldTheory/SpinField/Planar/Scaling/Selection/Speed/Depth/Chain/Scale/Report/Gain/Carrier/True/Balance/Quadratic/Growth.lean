module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Exponent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Size
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every fixed polynomial in the fine radius fits the same exponential
budget. Only its starting threshold depends on the degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter Reference
open Real (exp log)
open scoped Classical Topology

variable {P : Precision} {s N n I k m a : ℕ} {x y e R d D c C T : ℝ}

open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (loss)

variable {κ M L : ℝ}

def logRadius (R x : ℝ) := ⌈R*x⌉₊

theorem logRadius_lower (R x : ℝ) : R*x ≤ (logRadius R x:ℝ) :=
  Nat.le_ceil _

theorem logRadius_upper (hR : 0 < R) (hx : 0 ≤ x) : (logRadius R x:ℝ) ≤ R*x+1 :=
  (Nat.ceil_lt_add_one (by positivity : 0 ≤ R*x)).le

theorem eventual_growth (hR : 0 < R) (m j : ℕ) (hM : 0 ≤ M) :
    ∀ᶠ x : ℝ in atTop, ∀ n ≤ combine (128*logRadius R x) m,
      M * (1+(n:ℝ))^j ≤ exp x := by
  obtain ⟨B,hB,hb⟩ := power_decay j (by norm_num : (0:ℝ) < 1)
  let W := 1+128*(R+1)*(width m:ℝ)+m
  have hW : 0 < W := by unfold W; positivity
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (2*(M*W^j*B))] with x hx ht
  intro n hn
  have hu : 1+(n:ℝ) ≤ W*(1+x) := by
    have h₀ : (n:ℝ) ≤ (combine (128*logRadius R x) m:ℝ) := Nat.cast_le.mpr hn
    rw [combine] at h₀
    push_cast at h₀
    have h₁ := mul_le_mul_of_nonneg_right (logRadius_upper hR hx) (Nat.cast_nonneg (width m) (α := ℝ))
    unfold W
    linarith only [h₀,h₁,hx,mul_nonneg hx (Nat.cast_nonneg (width m)),
      mul_nonneg hx (Nat.cast_nonneg m),mul_pos hR (Nat.cast_pos.mpr (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m))]
  have hp : (1+x)^j ≤ B*exp (x/2) := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-(1*x)))
    refine (hb x hx).trans_eq ?_
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  have ht' : M*W^j*B ≤ exp (x/2) :=
    le_trans (by linarith only [ht]) (Real.add_one_le_exp (x/2))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu j) hM).trans ?_
  rw [mul_pow,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ht' (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add,add_halves])

theorem eventual_constant (L : ℝ) : ∀ᶠ x : ℝ in atTop, L ≤ exp x := by
  filter_upwards [eventually_ge_atTop L] with x hx
  exact le_trans (by linarith only [hx]) (Real.add_one_le_exp x)

theorem loss_price (κ : ℝ) (j n : ℕ) :
    4*loss κ (box n)*(1+(n:ℝ))^j ≤
      (4*(2+27*|log κ|))*(1+(n:ℝ))^(3+j) := by
  rw [pow_add,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hu : 1 ≤ (1+(n:ℝ))^3 := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have he := mul_le_mul_of_nonneg_right (box_size (Nat.le_succ n)) (abs_nonneg (log κ))
  rw [loss]
  linarith only [hu,he]

theorem eventual_word (hR : 0 < R) (a m : ℕ) (κ : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ hx : 256 ≤ x,
      WindowBound (exponential hx) κ (exp (-(4096*x))) a m (128*logRadius R x) := by
  filter_upwards [eventual_growth hR m 1 zero_le_one,
    eventual_growth hR m 3 (by norm_num : (0:ℝ) ≤ 27),
    eventual_growth hR m 3 (by positivity : (0:ℝ) ≤ 4*(2+27*|log κ|)),
    eventual_growth hR m (3+a) (by positivity : (0:ℝ) ≤ 4*(2+27*|log κ|))]
    with x h₁ h₂ h₃ h₄
  intro hx
  let n := combine (128*logRadius R x) m
  refine ⟨Real.exp_pos _,⟨?_,?_⟩,?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one,add_comm,pow_one,one_mul,exponential] using h₁ n le_rfl
  · exact (box_size (Nat.le_succ n)).trans (h₂ n le_rfl)
  · intro l hl
    have he := (loss_price κ 0 l).trans (h₃ l hl)
    rw [pow_zero,mul_one] at he
    exact (le_mul_of_one_le_left (Meet.Taylor.loss_nonneg _ _) (by norm_num : (1:ℝ) ≤ 4)).trans he
  intro l hl
  have he := mul_le_mul_of_nonneg_right ((loss_price κ a l).trans (h₄ l hl))
    (Real.exp_pos (-(4096*x))).le
  have hu : 2*logLevel κ a l (exp (-(4096*x))) ≤ exp x * exp (-(4096*x)) := by
    rw [logLevel]
    exact le_trans (le_of_eq (by ring)) he
  refine (pow_le_pow_left₀ (mul_nonneg zero_le_two
    (level_pos _ _ _ (Real.exp_pos _)).le) hu 2).trans_eq ?_
  rw [mul_pow,exponential_square hx]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
