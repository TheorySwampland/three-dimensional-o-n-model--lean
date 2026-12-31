module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk.Rotation
public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Definition
import ONModel3D.StatisticalMechanics.Cylinder.Sign.Visit
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Aligned

/-! Conditional on all the other spin coordinates, the residual amplitude
and the untouched transverse amplitude can be interchanged. The path may
visit any site repeatedly. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk

open Function MeasureTheory LeeYang
open LayerBridge.Capacity (Fixed integral_turn turn turn_other)
open FixedCenter.Large.Wick (sweep continuous_sweep sweep_comm)
open Depletion.Path (S continuous_S)

variable {I : Type} {N : ℕ+} {a b : Fin N} {u : (I → Spin N) → ℝ}
  {f g : (I → ℝ) → ℝ}

private theorem exchange_empty [Fintype I] (hab : a ≠ b) (hfix : Fixed a b u)
    (f g : (I → ℝ) → ℝ) :
    (∫ σ, u σ * (g |coord b σ| * f |coord a σ|) ∂prior I N) =
      ∫ σ, u σ * (f |coord b σ| * g |coord a σ|) ∂prior I N := by
  rw [← integral_turn a b (fun _ => 1) (Real.pi / 2)]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  let τ := turn a b (fun _ => 1) (Real.pi / 2) σ
  have h (i : I) : (τ i).val b = (σ i).val a ∧ -(τ i).val a = (σ i).val b := by
    simpa only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add,
      zero_sub] using FixedCenter.Large.Radial.turn_solve hab (Real.pi / 2) σ i
  have hb : |coord b τ| = |coord a σ| := funext fun i => congrArg abs (h i).1
  have ha : |coord a τ| = |coord b σ| := funext fun i =>
    (abs_neg _).symm.trans (congrArg abs (h i).2)
  change u τ * (g |coord b τ| * f |coord a τ|) = _
  rw [show u τ = u σ from hfix _ _ _, hb, ha, mul_comm (g _)]

variable [DecidableEq I]

private theorem sweep_abs (i : I) (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    sweep i (fun y => f |y|) x = sweep i f |x| := by
  rw [Sign.sweep_visit, Sign.sweep_visit]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have he : |Sign.visit i t x| = Sign.visit i t |x| := by
    funext j
    change |Sign.visit i t x j| = Sign.visit i t |x| j
    by_cases h : j = i
    · subst j
      simp only [Sign.visit, update_self, abs_mul, abs_of_nonneg ht.1]
      rfl
    simp only [Sign.visit, update_of_ne h]
    rfl
  change x i ^ 2 * f |Sign.visit i t x| = |x i| ^ 2 * f (Sign.visit i t |x|)
  rw [he, sq_abs]

private theorem commute (l : List I) (i : I) (hf : Continuous f) :
    S l (sweep i f) = sweep i (S l f) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [S, S, ih, sweep_comm j i (continuous_S l hf)]

private theorem exchange_list [Fintype I] (hab : a ≠ b) (hu : Continuous u) (hfix : Fixed a b u)
    (l : List I) (hf : Continuous f) (hg : Continuous g) :
    (∫ σ, u σ * (g |coord b σ| * S l f |coord a σ|) ∂prior I N) =
      ∫ σ, u σ * (f |coord b σ| * S l g |coord a σ|) ∂prior I N := by
  induction l generalizing g with
  | nil => exact exchange_empty hab hfix f g
  | cons i l ih =>
    have ha : Continuous fun y : I → ℝ => |y| :=
      continuous_pi fun k => (continuous_apply k).abs
    have hs := transfer hab hu hfix i
      (f := fun y => S l f |y|) (g := fun y => g |y|)
      ((continuous_S l hf).comp ha) (hg.comp ha)
    simp only [sweep_abs] at hs
    have he := ih (continuous_sweep i hg)
    rw [commute l i hg] at he
    rw [S, S]
    exact hs.trans he

/-- Any weight which cannot see the two coordinates can be retained when
exchanging the depleted first amplitude and the transverse amplitude. -/
theorem exchange [Fintype I] (hb : b ≠ 0) (hu : Continuous u)
    (hblind : ∀ σ τ : I → Spin N,
      (∀ i k, k ≠ 0 → k ≠ b → (σ i).val k = (τ i).val k) → u σ = u τ)
    (l : List I) (hf : Continuous f) (hg : Continuous g) :
    (∫ σ, u σ * (g (fun i => |(σ i).val b|) * S l f |Sign.axis σ|) ∂prior I N) =
      ∫ σ, u σ * (f (fun i => |(σ i).val b|) * S l g |Sign.axis σ|) ∂prior I N := by
  have hfix : Fixed 0 b u := fun r t σ => hblind _ _ fun i _ hk hk' =>
    turn_other hk hk' r t σ i
  exact exchange_list hb.symm hu hfix l hf hg

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk
