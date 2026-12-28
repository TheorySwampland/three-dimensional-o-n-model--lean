module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Profile
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Derivative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Leg
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Field
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Limit
import ONModel3D.StatisticalMechanics.Stiffness.Slab.Strip
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! # Angular partition functions for two nonnegative soft fields -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory Filter NonGaussian
open scoped Topology

open Angle Stiffness.Slab Real

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {J : E → ℝ} {a b : V → ℝ}

def turned (b : V → ℝ) (z : Circle) (σ : V → Spin 2) : ℝ :=
  ∑ x, b x * (XY.re z * (σ x).val 0 + XY.im z * (σ x).val 1)

theorem continuous_turned (b : V → ℝ) :
    Continuous fun p : Circle × (V → Spin 2) => turned b p.1 p.2 :=
  continuous_finsetSum _ fun x _ => continuous_const.mul
    (((XY.continuous_re.comp continuous_fst).mul
      ((ExternalField.Decay.continuous_coord x 0).comp continuous_snd)).add
    ((XY.continuous_im.comp continuous_fst).mul
      ((ExternalField.Decay.continuous_coord x 1).comp continuous_snd)))

def tilted (u v : E → V) (J : E → ℝ) (a b : V → ℝ) (z : Circle) : ℝ :=
  LeeYang.partition fun σ => act (N := 2) 0 u v J a σ + turned b z σ

theorem tilted_pos (u v : E → V) (J : E → ℝ) (a b : V → ℝ) (z : Circle) :
    0 < tilted u v J a b z :=
  LeeYang.partition_pos ((continuous_act _ _ _ _ _).add
    ((continuous_turned b).comp (continuous_const.prodMk continuous_id)))

theorem continuous_tilted (u v : E → V) (J : E → ℝ) (a b : V → ℝ) :
    Continuous (fun z => tilted u v J a b z) := by
  simpa only [Measure.restrict_univ, tilted, LeeYang.partition] using
    continuous_parametric_integral_of_continuous (μ := LeeYang.prior V 2)
      (f := fun z σ => exp (act (N := 2) 0 u v J a σ + turned b z σ))
      ((((continuous_act _ _ _ _ _).comp continuous_snd).add (continuous_turned b)).rexp)
      isCompact_univ

private theorem norm_leg (θ : ℝ) :
    ‖legValue (N := 2) 0 1 u v J (site V) (Sum.elim a b) (turn V) θ‖ =
      tilted u v J a b (Circle.exp θ) := by
  suffices h : legValue (N := 2) 0 1 u v J (site V) (Sum.elim a b) (turn V) θ =
      (tilted u v J a b (Circle.exp θ) : ℂ) by
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (tilted_pos _ _ _ _ _ _)]
  rw [tilted, LeeYang.partition, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [Complex.ofReal_exp]
  apply congrArg Complex.exp
  simp [legAction, act, turned, LeeYang.projection, Fintype.sum_sum_type, turn, site,
    exp_re, exp_im, add_assoc]

private theorem profile_pos (hJ : ∀ e, 0 ≤ J e) (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 ≤ b x) :
    Profile (tilted u v J a b) (cross u v J a b) := by
  classical
  have hg (k : V ⊕ V) : 0 ≤ Sum.elim a b k := by
    cases k with
    | inl x => exact (ha x).le
    | inr x => exact hb x
  have hd (k : V ⊕ V) : turn V k = 0 ∨ turn V k = -1 := by
    cases k <;> simp [turn]
  have hs (x : V) : ∃ k, site V k = x ∧ 0 < Sum.elim a b k :=
    ⟨.inl x, rfl, ha x⟩
  obtain ⟨f, hf, he⟩ := exists_defect
    (differentiable_legValue (N := 2) (i := 0) (j := 1) (u := u) (v := v)
      (J := J) (κ := site V) (g := Sum.elim a b) (d := turn V)) (legValue_neg (by decide))
      (leg_period hd)
  refine profile_of_formula hf (located_of_strip he (leg_strip hJ hg hd hs))
    (angular_growth he hJ hg hd) ?_ (tilted_pos _ _ _ _ _) ?_ ?_
  · rw [← second_angle hf he, second_legValue, curvature_pair, ← he 0]
    simp
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg
      (mul_nonneg (ha x).le (hb y)) (kernel_nonneg (by decide) hJ _ _)
  · intro z
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [exp_re, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos, he, norm_leg]

private theorem continuous_tilted_first (u v : E → V) (J : E → ℝ) (a b : V → ℝ)
    (z : Circle) :
    Continuous fun t : ℝ => tilted u v J (fun x => a x + t) b z := by
  have hz : Continuous (turned b z) :=
    (continuous_turned b).comp (continuous_const.prodMk continuous_id)
  simpa only [Measure.restrict_univ, tilted, LeeYang.partition] using
    continuous_parametric_integral_of_continuous (μ := LeeYang.prior V 2)
      (f := fun t σ => exp (act (N := 2) 0 u v J (fun x => a x + t) σ + turned b z σ))
      (((continuous_first u v J a).add (hz.comp continuous_snd)).rexp) isCompact_univ

theorem tilted_profile (hJ : ∀ e, 0 ≤ J e) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    Profile (tilted u v J a b) (cross u v J a b) := by
  refine Profile.limit (l := 𝓝[>] (0 : ℝ))
    (G := fun t => tilted u v J (fun x => a x + t) b)
    (L := fun t => cross u v J (fun x => a x + t) b) (tilted_pos _ _ _ _ _) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact profile_pos hJ (fun x => add_pos_of_nonneg_of_pos (ha x) ht) hb
  · intro z
    simpa only [add_zero] using (continuous_tilted_first u v J a b z).continuousWithinAt
      (s := Set.Ioi (0 : ℝ)) (x := 0) |>.tendsto
  · simpa only [add_zero] using (continuous_cross_first u v J a b).continuousWithinAt
      (s := Set.Ioi (0 : ℝ)) (x := 0) |>.tendsto

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
