module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Schedule

/-!
# A fixed row of the physical template schedule

For a fixed positive upper observation radius, every sufficiently small
physical width gives the same cubic bound. The starting mesh can depend
on that width and on the chosen observation radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

namespace Visitor


structure Row (Δ B : ℝ) (z : Spacing → Spacing) (C : ℝ)
    (j : ℕ) (a : Spacing) (R : ℕ+) : Prop where
  large : j + 1 ≤ R.val
  small : a.val * R.val ≤ 1 / ((j : ℝ) + 1)
  close : |ratio Δ z a R - 1| ≤ 1 / ((j : ℝ) + 1)
  estimate : ∀ k : ℕ, 16 * R.val ≤ k → a.val * k ≤ (j : ℝ) + 1 →
    ∀ A : Tensor, UnitTest A →
      (a.val * k)^3 * prediction (physical Δ B z a R A) k ≤ C

theorem physical_le {D : ℝ} {a : Spacing} {R : ℕ+}
    (hr : 1 / 2 ≤ ratio Δ z a R) (A : Tensor) {k : ℕ}
    (hu : (k : ℝ)^3 * prediction (template Δ B z R A) k ≤ D) :
    (a.val * k)^3 * prediction (physical Δ B z a R A) k ≤ 2 * D := by
  have hn := mul_nonneg (pow_nonneg (mul_nonneg a.property.le (Nat.cast_nonneg k)) 3)
    (prediction_nonneg (physical Δ B z a R A) k)
  have h := (mul_le_mul_of_nonneg_right hr hn).trans
    ((unit_prediction Δ B z a R A k).trans_le hu)
  linarith only [h]

theorem rows (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) {a : ℕ → Spacing} (ha : Vanishing a) :
    ∃ C : ℝ, 0 < C ∧ Compatible a (fun j k R => Row Δ B z C j (a k) R) := by
  obtain ⟨D, hD, hd⟩ := cube hν hS h ht B
  refine ⟨2 * D, by positivity, fun j => ?_⟩
  have hs : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds] with t ht' ht₀
  have ht : 0 < t := ht'
  obtain ⟨L, hL⟩ := exists_nat_gt (((j : ℝ) + 1) / (t / 2))
  have hL' := (div_lt_iff₀ (half_pos ht)).mp hL
  let R := fun k => width t (a k)
  have hr : Tendsto R atTop atTop := width_tendsto ha ht
  have hsp := spread_tendsto ha ht
  have hq := ratio_tendsto hν hS h hr ht hsp
  have hc := (hq.sub_const 1).abs
  rw [sub_self, abs_zero] at hc
  filter_upwards [hr.eventually (hd L), (tendsto_PNat_val_atTop_atTop.comp hr).eventually_ge_atTop (j+1),
    hsp.eventually_le_const ht₀, hsp.eventually_const_le (half_lt_self ht),
    hq.eventually_const_le (by norm_num : (1:ℝ) / 2 < 1), hc.eventually_le_const hs]
    with n hn hlarge hsmall hl hw hclose
  refine ⟨hlarge, hsmall, hclose, fun k hk hk' A hA => ?_⟩
  apply physical_le hw A
  have hle : k ≤ L * (R n).val := by
    have h₀ : (k : ℝ) ≤ (L : ℝ) * (R n).val := by
      apply le_of_mul_le_mul_left _ (a n).property
      rw [mul_left_comm]
      exact (hk'.trans hL'.le).trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
    exact_mod_cast h₀
  exact hn k hk (hle.trans (Nat.mul_le_mul_left L (by omega))) A hA

end Visitor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
