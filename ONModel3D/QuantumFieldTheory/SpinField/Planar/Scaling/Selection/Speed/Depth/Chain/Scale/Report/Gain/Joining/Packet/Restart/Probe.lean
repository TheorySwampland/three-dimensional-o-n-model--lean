module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Mean
import Mathlib.Tactic.NormNum

/-! A bounded continuous magnetic probe passes through every finite update. The integrated discrepancy controls the cost of passage to a limiting reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology BoundedContinuousFunction

namespace Restart

variable {A : Type} [Fintype A] {m n : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {μ : FieldLaw 2} {P Q U W : Reader A}
    {Δ a u κ δ r : ℝ}


open Recovery.Letter (Word)
variable {I : Type*} {l : Filter I} {ν : I → FieldLaw 2} {d : I → ℝ}
    {B : ℝ} {f : Field 2 → ℝ → ℝ}

private theorem lower (hν : Tendsto ν l (𝓝 μ)) (hd : Tendsto d l (𝓝 Δ))
    (hf : Continuous (Function.uncurry f)) (hb : ∀ ω t, ‖f ω t‖ ≤ B)
    (hr : r < ∫ ω, f ω Δ ∂μ.toMeasure) :
    ∀ᶠ i in l, r < ∫ ω, f ω (d i) ∂(ν i).toMeasure := by
  let bad := {i | ¬ r < ∫ ω, f ω (d i) ∂(ν i).toMeasure}
  by_contra hn
  have : (l ⊓ Filter.principal bad).NeBot := frequently_iff_neBot.mp (not_eventually.mp hn)
  refine hr.not_ge (minimum (l := l ⊓ Filter.principal bad) (hν.mono_left inf_le_left)
    (hd.mono_left inf_le_left) hf hb fun ε hε => ?_)
  refine eventually_inf_principal.mpr (.of_forall fun i hi => ?_)
  exact (le_of_not_gt hi).trans (le_add_of_nonneg_right hε.le)

theorem joint_integral (hν : Tendsto ν l (𝓝 μ)) (hd : Tendsto d l (𝓝 Δ))
    (hf : Continuous (Function.uncurry f)) (hb : ∀ ω t, ‖f ω t‖ ≤ B) :
    Tendsto (fun i => ∫ ω, f ω (d i) ∂(ν i).toMeasure) l (𝓝 (∫ ω, f ω Δ ∂μ.toMeasure)) := by
  refine tendsto_order.mpr ⟨fun _ hr => lower hν hd hf hb hr,fun r hr => ?_⟩
  have h := lower (f := fun ω t => -f ω t) hν hd hf.neg
    (fun ω t => (norm_neg _).trans_le (hb ω t)) (r := -r)
  simp only [integral_neg,neg_lt_neg_iff] at h
  exact h hr

def probe (μ : FieldLaw 2) (W : Reader A) (x : Word A n) (H : Field 2 →ᵇ ℝ) :=
  ∫ ω, probability W (box n) x ω * H ω ∂μ.toMeasure

theorem finite (hν : Tendsto ν l (𝓝 μ)) (hd : Tendsto d l (𝓝 Δ))
    {X : ℝ → Reader A} (hx : Joint X) (x : Word A n) (H : Field 2 →ᵇ ℝ) :
    Tendsto (fun i => probe (ν i) (X (d i)) x H) l (𝓝 (probe μ (X Δ) x H)) := by
  apply joint_integral (f := fun ω t => probability (X t) (box n) x ω * H ω)
    (B := ‖H‖) hν hd
  · refine Continuous.mul (continuous_finsetProd _ fun j _ => ?_) (H.continuous.comp continuous_fst)
    exact (hx (x j)).comp ((((Reference.translate j.val).precomp ℝ).continuous.comp
      continuous_fst).prodMk continuous_snd)
  intro ω t
  have hp := Image.weight_bounds (X t) (box n) x ω
  rw [norm_mul,Real.norm_of_nonneg hp.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hp.2).trans (H.norm_coe_le_norm ω)

theorem probe_integrable (μ : FieldLaw 2) (W : Reader A) (x : Word A n) (H : Field 2 →ᵇ ℝ) :
    Integrable (fun ω => probability W (box n) x ω * H ω) μ.toMeasure :=
  Image.weighted_integrable (Image.weight_measurable W (box n) x) (Image.weight_bounds W (box n) x)
    ((integrable_const ‖H‖).mono' H.continuous.aestronglyMeasurable
      (.of_forall (fun ω => H.norm_coe_le_norm ω)))

theorem probe_diff (hμ : ConformalLaw μ Δ) (P Q : Reader A) (x : Word A n) (H : Field 2 →ᵇ ℝ) :
    dist (probe μ P x H) (probe μ Q x H) ≤ (‖H‖*(box n).card)*cost μ P Q := by
  let f : Word A n → ℝ := fun y => if y = x then 1 else 0
  have hf (y) : |f y| ≤ 1 := by unfold f; split <;> norm_num
  have he (W : Reader A) (ω) : mean W n f ω = probability W (box n) x ω := by
    simp [mean,f]
  have hb := mean_change hμ P Q zero_le_one hf
  simp only [he,one_mul] at hb
  rw [Real.dist_eq,probe,probe,← integral_sub (probe_integrable μ P x H)
    (probe_integrable μ Q x H),mul_assoc]
  refine (abs_integral_le_integral_abs).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hb (norm_nonneg H)))
  have hi (W : Reader A) : Integrable (fun ω => probability W (box n) x ω) μ.toMeasure := by
    simp only [← he]
    exact (mean_mem W n f μ 1).integrable (by norm_num)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (((hi P).sub (hi Q)).abs.const_mul ‖H‖) (.of_forall fun ω => ?_)
  dsimp only
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.trans_le (H.norm_coe_le_norm ω))
    (abs_nonneg _)

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
