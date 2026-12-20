module

public import ONModel3D.StatisticalMechanics.Prism.Positive
public import ONModel3D.StatisticalMechanics.Prism.Transfer
import Mathlib.Tactic.Ring

/-! The transfer of a free spin prism in center.md, line 3, and
prism/bridge.md, lines 3–12. Each link includes half the energy of
each of its two layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {B : Finset Site} {β : ℝ}

def endWeight (N : ℕ+) (B : Finset Site) (β : ℝ) : C(Pattern N B, ℝ) :=
  ⟨fun x => Real.sqrt (weight β B 0 x), (continuous_weight β B 0).sqrt⟩

theorem endWeight_pos (β : ℝ) (x : Pattern N B) : 0 < endWeight N B β x :=
  Real.sqrt_pos.mpr (Real.exp_pos _)

theorem endWeight_sq (β : ℝ) (x : Pattern N B) : endWeight N B β x ^ 2 = weight β B 0 x :=
  Real.sq_sqrt (Real.exp_pos _).le

def spin (N : ℕ+) (B : Finset Site) {β : ℝ} (hβ : 0 ≤ β) : Transfer (Pattern N B) where
  ρ := reference N B
  prob := inferInstance
  b := endWeight N B β
  T := ContinuousMap.curry
    (⟨fun z => endWeight N B β z.1 * kernel N B β z.1 z.2 * endWeight N B β z.2,
      (((endWeight N B β).continuous.comp continuous_fst).mul
        (((kernel N B β).continuous.comp continuous_fst).eval continuous_snd)).mul
        ((endWeight N B β).continuous.comp continuous_snd)⟩ : C(Pattern N B × Pattern N B, ℝ))
  b_pos := endWeight_pos β
  T_pos x y := mul_pos (mul_pos (endWeight_pos β x) (kernel_pos β x y)) (endWeight_pos β y)
  symm x y := by
    change endWeight N B β x * kernel N B β x y * endWeight N B β y =
      endWeight N B β y * kernel N B β y x * endWeight N B β x
    rw [kernel_symm β x y]
    ac_rfl
  psd f := by
    let b := endWeight N B β
    have he (x : Pattern N B) :
        (∫ y, b x * kernel N B β x y * b y * f y ∂reference N B) =
          b x * ∫ y, kernel N B β x y * (b * f) y ∂reference N B := by
      simp only [ContinuousMap.mul_apply, mul_assoc, integral_const_mul]
    change 0 ≤ ∫ x, f x * (∫ y, b x * kernel N B β x y * b y * f y ∂reference N B)
      ∂reference N B
    simp_rw [he, ← mul_assoc, mul_comm (f _) (b _)]
    exact kernel_nonneg hβ (b * f)

theorem spin_ρ (N : ℕ+) (B : Finset Site) (hβ : 0 ≤ β) :
    (spin N B hβ).ρ = reference N B := rfl

theorem spin_b (N : ℕ+) (B : Finset Site) (hβ : 0 ≤ β) :
    (spin N B hβ).b = endWeight N B β := rfl

theorem spin_T (hβ : 0 ≤ β) (x y : Pattern N B) :
    (spin N B hβ).T x y = endWeight N B β x * kernel N B β x y * endWeight N B β y := rfl

theorem kernel_bounds (hβ : 0 ≤ β) (x y : Pattern N B) :
    kernel N B β x y ∈ Set.Icc (Real.exp (-(β * B.card))) (Real.exp (β * B.card)) := by
  have he : |∑ i : ↥B, ⟪(x i).val, (y i).val⟫_ℝ| ≤ (B.card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans_eq (by simp)
    simpa only [norm_eq_of_mem_sphere, one_mul] using abs_real_inner_le_norm (x i).val (y i).val
  rw [kernel_apply, Set.mem_Icc, Real.exp_le_exp, Real.exp_le_exp, ← mul_neg]
  exact ⟨mul_le_mul_of_nonneg_left (abs_le.mp he).1 hβ,
    mul_le_mul_of_nonneg_left (abs_le.mp he).2 hβ⟩

theorem spin_state_ratio (hβ : 0 ≤ β) (x : Pattern N B) :
    (spin N B hβ).state 1 x / (spin N B hβ).state 0 x =
      ∫ z, kernel N B β x z * weight β B 0 z ∂reference N B := by
  rw [Transfer.state_succ_apply _ 0, Transfer.state_zero, spin_b, spin_ρ]
  simp only [spin_T, mul_assoc, ← sq, endWeight_sq, integral_const_mul]
  exact mul_div_cancel_left₀ _ (endWeight_pos β x).ne'

theorem spin_state_ratio_le (hβ : 0 ≤ β) (x y : Pattern N B) :
    (spin N B hβ).state 1 x / (spin N B hβ).state 0 x ≤
      Real.exp (2 * β * B.card) * ((spin N B hβ).state 1 y / (spin N B hβ).state 0 y) := by
  have hc (a : Pattern N B) : Continuous (fun z => kernel N B β a z * weight β B 0 z) :=
    (kernel N B β a).continuous.mul (continuous_weight β B 0)
  rw [spin_state_ratio, spin_state_ratio, ← integral_const_mul]
  refine integral_mono ((hc x).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hc y).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)) fun z => ?_
  dsimp only
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (kernel_bounds hβ x z).2.trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (kernel_bounds hβ y z).1
    (Real.exp_pos _).le)
  rw [← Real.exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
