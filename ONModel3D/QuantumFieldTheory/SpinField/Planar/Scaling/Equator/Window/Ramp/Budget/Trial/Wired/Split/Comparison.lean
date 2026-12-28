module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Definition
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorOrder

/-! Removing part of the external field increases the normalized
terminal vacuum at every remaining radius. Positivity of each physical
line preserves this inequality for a fixed pair of exit sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Split

open NonGaussian.Bridge
open Current.Field.Time.Exchange (attach partition)
open Current.Field.Trail (full line)
open Thermal.Length.Source (table)

variable {V E : Type} [Fintype V] [Fintype E] (G : NonGaussian.Bridge.Graph V E)
    {f a : V → ℝ} (hf : 0 ≤ f) (ha : 0 ≤ a)

theorem compare (h : a ≤ f) :
    partition G ha 1 full • partition G hf 1 ≤ partition G hf 1 full • partition G ha 1 := by
  intro q
  change (partition G ha 1 full • partition G hf 1) q ≤
    (partition G hf 1 full • partition G ha 1) q
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_comm (partition G ha 1 full),mul_comm (partition G hf 1 full)]
  let r := table q.val 1
  let w := table (full : Current.Field.Trail.Radius V).val 1
  have hr : r ≤ w := by
    rintro (_|x)
    · exact le_rfl
    exact q.property.2 x
  refine OrderedPhase.Radial.rotor_partition_lattice (attach G hf).charge
    ((attach G ha).weaken_nonneg r) ?_ ((attach G ha).weaken_mono hr)
      (U := (attach G hf).weaken w) ?_
  · rintro (e | x)
    · exact le_rfl
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h x) (Real.sqrt_nonneg (r (some x)))) (Real.sqrt_nonneg _)
  · rintro (e | x)
    · simp [Graph.weaken,attach,w]
    simp only [Pi.sub_apply,Graph.weaken,attach,Sum.elim_inr,w,table,
      Current.Field.Trail.full,Pi.one_apply,Real.sqrt_one,mul_one]
    rw [← sub_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (h x)) (Real.sqrt_le_one.mpr (q.property.2 x))

variable [DecidableEq V]

theorem line_mono (x y : V) : Monotone (line G x y) := by
  intro F H h
  rw [← sub_nonneg,← map_sub]
  exact Current.Field.Trail.line_nonneg _ (sub_nonneg.mpr h) _ _

theorem pair_le (h : a ≤ f) (x y z : V) :
    line G y x (line G z x (partition G hf 1)) full / partition G hf 1 full ≤
      line G y x (line G z x (partition G ha 1)) full / partition G ha 1 full := by
  have ht := line_mono G y x (line_mono G z x (compare G hf ha h))
  rw [map_smul,map_smul,map_smul,map_smul] at ht
  rw [div_le_div_iff₀ (Current.Field.Time.Exchange.partition_pos G hf 1 full)
    (Current.Field.Time.Exchange.partition_pos G ha 1 full),mul_comm,mul_comm _ (partition G hf 1 full)]
  exact ht full

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Split
