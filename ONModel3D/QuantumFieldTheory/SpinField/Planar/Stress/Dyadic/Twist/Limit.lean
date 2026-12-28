module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Field
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Allowing sites without any field

Adding a small positive field to the first group puts every vertex
strictly inside the Lee–Yang cone. All finite-volume integrals and the
cross term are continuous as this perturbation tends to zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics Stiffness.Slab Real MeasureTheory
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {J : E → ℝ} {a b : V → ℝ}

private theorem continuous_first (u v : E → V) (J : E → ℝ) (a : V → ℝ) :
    Continuous fun p : ℝ × (V → Spin 2) =>
      act (N := 2) 0 u v J (fun x => a x + p.1) p.2 := by
  refine ((LayerBridge.Capacity.continuous_exchange u v J 2).comp continuous_snd).add ?_
  exact continuous_finsetSum _ fun x _ =>
    (continuous_const.add continuous_fst).mul
      ((ExternalField.Decay.continuous_coord x (0 : Fin (2 : ℕ+))).comp continuous_snd)

private theorem continuous_integral_first
    (u v : E → V) (J : E → ℝ) (a : V → ℝ)
    {F : (V → Spin 2) → ℝ} (hF : Continuous F) :
    Continuous fun t : ℝ => ∫ σ, F σ *
      exp (act (N := 2) 0 u v J (fun x => a x + t) σ) ∂LeeYang.prior V 2 := by
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := LeeYang.prior V 2)
    (f := fun t σ => F σ * exp (act (N := 2) 0 u v J (fun x => a x + t) σ))
    ((hF.comp continuous_snd).mul (continuous_first u v J a).rexp) isCompact_univ

private theorem continuous_kernel_first (u v : E → V) (J : E → ℝ) (a : V → ℝ)
    (x y : V) :
    Continuous fun t : ℝ => kernel (N := 2) 0 1 u v J (fun i => a i + t) x y := by
  have hc : Continuous fun σ : V → Spin 2 => (σ x).val 1 * (σ y).val 1 :=
    (ExternalField.Decay.continuous_coord x 1).mul (ExternalField.Decay.continuous_coord y 1)
  have hd : Continuous fun t : ℝ =>
      LeeYang.partition (act (N := 2) 0 u v J (fun i => a i + t)) := by
    simpa only [LeeYang.partition, one_mul] using continuous_integral_first u v J a
      (F := fun _ => 1) continuous_const
  exact (continuous_integral_first u v J a hc).div hd (fun _ =>
    (LeeYang.partition_pos (continuous_act _ _ _ _ _)).ne')

private theorem continuous_cross_first (u v : E → V) (J : E → ℝ) (a b : V → ℝ) :
    Continuous fun t : ℝ => cross u v J (fun x => a x + t) b := by
  unfold cross Susceptibility.Ray.T
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    ((continuous_const.add continuous_id').mul continuous_const).mul ?_
  simpa only [Pi.add_def, add_right_comm (a _) _ (b _)] using
    continuous_kernel_first u v J (a + b) x y

private theorem continuous_jointZ_first (u v : E → V) (J : E → ℝ) (a b : V → ℝ)
    (j : Fin (2 : ℕ+)) :
    Continuous fun t : ℝ => jointZ u v J (fun x => a x + t) b j := by
  simpa only [Measure.restrict_univ, jointZ, LeeYang.partition] using
    continuous_parametric_integral_of_continuous (μ := LeeYang.prior V 2)
      (f := fun t σ => exp (act (N := 2) 0 u v J (fun x => a x + t) σ +
        LeeYang.projection (N := 2) b j σ))
      (((continuous_first u v J a).add
        ((LeeYang.continuous_projection (N := 2) b j).comp continuous_snd)).rexp)
      isCompact_univ

/-- A single transverse measurement controls the partition cost at a right angle. -/
theorem jointZ_le (hJ : ∀ e, 0 ≤ J e) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    jointZ u v J a b 0 ≤ Real.exp (2 * cross u v J a b) * jointZ u v J a b 1 := by
  have hleft := (continuous_jointZ_first u v J a b 0).continuousWithinAt
    (s := Set.Ioi (0 : ℝ)) (x := 0)
  have hright := (((continuous_cross_first u v J a b).const_mul 2).rexp.mul
    (continuous_jointZ_first u v J a b 1)).continuousWithinAt
      (s := Set.Ioi (0 : ℝ)) (x := 0)
  have he := le_of_tendsto_of_tendsto hleft.tendsto hright.tendsto (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact jointZ_le_of_pos hJ (fun x => add_pos_of_nonneg_of_pos (ha x) ht) hb)
  simpa only [Pi.mul_apply, add_zero] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
