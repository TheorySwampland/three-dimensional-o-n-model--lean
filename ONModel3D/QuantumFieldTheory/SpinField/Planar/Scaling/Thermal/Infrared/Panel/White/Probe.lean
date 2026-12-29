module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first harmonic cannot be too small. Test the actual wired
law against the untruncated trial and use its second moment in the
reference state. This direction requires no two-leg replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe

open MeasureTheory StatisticalMechanics LayerBridge.Exterior
open Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Relay
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open StatisticalMechanics.PhaseDiagram LayerBridge.Surface

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {D A F : Finset Site} {α C B : ℝ} {o : Site} {l d : ℕ}

private theorem weighted_reading (v : SpinSpace 2) {z : ℝ} (h : |z| ≤ B) :
    128 * (v 0 * z) ≤ B * (‖v‖ ^ 2 + 4096) := by
  have hv : |v 0| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hz : v 0 * z ≤ ‖v‖ * B := (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul hv h (abs_nonneg _) (norm_nonneg _)))
  have he : 128 * ‖v‖ ≤ ‖v‖ ^ 2 + 4096 := by linarith only [sq_nonneg (‖v‖ - 64)]
  linarith only [hz, mul_le_mul_of_nonneg_left he ((abs_nonneg _).trans h)]

theorem reading_le (hμ : ResamplesWindow β A μ) (hA : A ⊆ D) (hF : F ⊆ A)
    (a : ℝ) (hw : ∀ x, |wire β μ D A x 0| ≤ B) :
    128 * alignedMean β D (reading F a) ≤
      B * ((∫ σ, ‖reading F a σ‖ ^ 2 ∂μ.toMeasure) + 4096) := by
  have hw' := (continuous_wire β μ D A 0).comp (continuous_read A)
  have hu : Continuous fun σ => reading F a σ 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_reading F a)
  have hi : Integrable (fun σ => ‖reading F a σ‖ ^ 2) μ.toMeasure :=
    ((continuous_reading F a).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => reading F a σ 0 * wire β μ D A (read A σ) 0) μ.toMeasure :=
    (hu.mul hw').integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := integral_mono (hj.const_mul 128) ((hi.add (integrable_const 4096)).const_mul B)
    (fun σ => weighted_reading (reading F a σ) (hw (read A σ)))
  simp only [Pi.add_apply] at he
  rw [integral_const_mul, integral_const_mul, integral_add hi (integrable_const _),
    integral_const, probReal_univ, one_smul] at he
  erw [reading_matrix hμ hA hF a 0 0, ite_eq_left rfl] at he
  exact he

variable {τ : Length.Band}

theorem probe_lower (a : Power.Row (XY.freeState τ) α C (8*d)) (hl : 1 ≤ l) (hd : l ≤ d)
    (hB : 0 ≤ B)
    (hw : ∀ y, |wire τ (XY.freeState τ) (move o (box d)) (move o (box l)) y 0| ≤ B) :
    leg (XY.freeState τ) d / leg (XY.freeState τ) l ≤ 4096 * C ^ 2 * B := by
  have hL := leg_pos a.free l
  have hC := zero_lt_one.trans_le a.constant
  have hA := cube_inside o hd
  have hF := offset_subset o l
  have hν := XY.freeState_free (Length.in_band τ.property).1.le
  have hμ := inRegion_of_gibbs (free_isGibbs hν) (move o (box d))
  have h := reading_le (hμ _ hA).window hA hF (1 / leg (XY.freeState τ) l) hw
  have hM := trial_square (o := o) a hl (by omega) 1
  have hm := aligned_lower τ o (hl.trans hd) (hF.trans hA) (offset_nonempty _ _)
    (by positivity : 0 ≤ 1 / leg (XY.freeState τ) l)
  change 1 / leg (XY.freeState τ) l * (leg (XY.freeState τ) (8 * d) / 2) ≤ _ at hm
  have ht : 128 * (1 / leg (XY.freeState τ) l * (leg (XY.freeState τ) (8 * d) / 2)) ≤ B * (8192 * C) := by
    refine ((mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 128)).trans h).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [hM, a.constant]) hB
  calc
    _ ≤ 32 * C * leg (XY.freeState τ) (8 * d) / leg (XY.freeState τ) l := div_le_div_of_nonneg_right
      (eight_leg a (hl.trans hd) le_rfl) hL.le
    _ = C / 2 * (128 * (1 / leg (XY.freeState τ) l * (leg (XY.freeState τ) (8 * d) / 2))) := by ring
    _ ≤ C / 2 * (B * (8192 * C)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring


theorem first_lower (ht : Current.BoundedTwist) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (τ : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d →
      (8:ℝ) * d * m τ ≤ 1 →
      harmonic τ (XY.freeState τ) (move o (box d)) (move o (box l)) 1 ≤ 1/8 →
      leg (XY.freeState τ) d / leg (XY.freeState τ) l ≤
        H * harmonic τ (XY.freeState τ) (move o (box d)) (move o (box l)) 1 := by
  obtain ⟨α,C,_,_,hc,h⟩ := Power.rows_of_current ht
  refine ⟨16384 * C ^ 2, one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hc),
    fun τ o l d hl hd hm hu => ?_⟩
  have ha := h τ τ.property (8*d) (by simpa using hm)
  have hh := cube_inside o hd
  have hb := (Length.in_band τ.property).1.le
  have hν := XY.freeState_free hb
  have hn := Angle.harmonic_nonneg hb (XY.freeState τ) hh 1
  have hi := Angle.Invariant.full hν (move o (box l))
  have hw := inRegion_of_gibbs (free_isGibbs hν) (move o (box d)) _ le_rfl
  have hf := Angle.wire_harmonic hb hi hw hh hu (Quarter.full hb hh hν)
  exact (probe_lower ha hl hd (by positivity) (fun y => hf y 0)).trans_eq (by ring)

theorem positive (ht : Current.BoundedTwist) (β : Length.Band) (o : Site) (l d : ℕ)
    (hl : 1 ≤ l) (hd : l ≤ d) (hm : (8:ℝ) * d * m β ≤ 1) :
    0 < harmonic β (XY.freeState β) (move o (box d)) (move o (box l)) 1 := by
  obtain ⟨H,hH,h⟩ := first_lower ht
  by_contra! hh
  have ha := Length.Return.Active.band β
  exact (div_pos (leg_pos ha d) (leg_pos ha l)).not_ge ((h β o l d hl hd hm
    (hh.trans (by norm_num))).trans
    (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hH) hh))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe
end
