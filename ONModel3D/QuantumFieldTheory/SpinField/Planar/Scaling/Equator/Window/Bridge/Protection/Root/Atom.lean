module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root.Moment
import Mathlib.Tactic.FinCases

/-! Count a moving half-edge and its fixed partner in one of the
two real colors. The angular factor for the other color is retained
throughout the motion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root

open MeasureTheory NonGaussian Colour
open NonGaussian.Bridge (Graph)
open NonGaussian.Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) (n : Config E) (c : Fin 2) {q : I → ℝ}

def coeff := ∏ i, ∏ e, g.coupling e ^ n i e / (Nat.factorial (n i e) : ℝ)

def base (x i : I) := d g (n c) i + if x = i then 1 else 0

def value (m : I → ℕ) (q : I → ℝ) :=
  coeff g n * ∏ i, M (q i) (m i) (d g (n c.rev) i)

def leg (x a : I) : Reading I :=
  fun q => ENNReal.ofReal (value g n c (fun i => base g n c x i + if a = i then 1 else 0) q)

def release (x a : I) : Reading I :=
  fun q => ENNReal.ofReal (value g n c (fun i => base g n c x i - if a = i then 1 else 0) q)

omit [Fintype I] [DecidableEq I] in
theorem coeff_nonneg : 0 ≤ coeff g n :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun e _ =>
    div_nonneg (pow_nonneg (g.nonneg e) _) (Nat.cast_nonneg _)

theorem value_nonneg (m : I → ℕ) (hq : 0 ≤ q) : 0 ≤ value g n c m q :=
  mul_nonneg (coeff_nonneg g n) (Finset.prod_nonneg fun i _ => nonneg (hq i) _ _)

theorem continuous_value (m : I → ℕ) : Continuous (value g n c m) :=
  continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (continuous _ _).comp (continuous_apply i))

theorem measurable_leg (x a : I) : Measurable (leg g n c x a) :=
  (continuous_value g n c _).measurable.ennreal_ofReal

theorem measurable_release (x a : I) : Measurable (release g n c x a) :=
  (continuous_value g n c _).measurable.ennreal_ofReal

theorem value_empty (q : I → ℝ) :
    ENNReal.ofReal (value g n c (d g (n c)) q) = Colour.weight g q n := by
  unfold value Colour.weight coeff
  fin_cases c
  · rfl
  congr 2
  exact Finset.prod_congr rfl fun _ _ => exchange ..

theorem release_end (x : I) (q : I → ℝ) : release g n c x x q = Colour.weight g q n := by
  unfold release base
  simp only [Nat.add_sub_cancel]
  exact value_empty ..

theorem leg_eq (x a : I) (hq : 0 ≤ q) :
    leg g n c x a q =
      ((base g n c x a : ℝ≥0∞) / 2) * primitive a (release g n c x a) q := by
  let m (i : I) := base g n c x i - if a = i then 1 else 0
  let C := coeff g n * ∏ i ∈ Finset.univ.erase a,
    M (q i) (base g n c x i) (d g (n c.rev) i)
  have hr (t : ℝ) : value g n c m (Function.update q a t) =
      C * M t (base g n c x a - 1) (d g (n c.rev) a) := by
    rw [value,← Finset.prod_erase_mul _ _ (Finset.mem_univ a),← mul_assoc]
    congr 1
    · unfold C
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => ?_)
      have h := (Finset.mem_erase.mp hi).1
      simp [m,h,Ne.symm h]
    simp [m]
  have hl : value g n c (fun i => base g n c x i + if a = i then 1 else 0) q =
      C * M (q a) (base g n c x a + 1) (d g (n c.rev) a) := by
    rw [value,← Finset.prod_erase_mul _ _ (Finset.mem_univ a),← mul_assoc]
    congr 1
    · unfold C
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => ?_)
      simp [(Finset.mem_erase.mp hi).1.symm]
    simp
  have ht : primitive a (release g n c x a) q =
      ENNReal.ofReal (∫ t in (0:ℝ)..q a, value g n c m (Function.update q a t)) :=
    NonGaussian.Bridge.hold_real a (continuous_value g n c m) (NonGaussian.Bridge.initial q)
      hq fun _ hp _ => value_nonneg g n c m hp
  rw [leg,ht,hl,extra]
  simp_rw [hr]
  rw [intervalIntegral.integral_const_mul,mul_left_comm,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root
end
