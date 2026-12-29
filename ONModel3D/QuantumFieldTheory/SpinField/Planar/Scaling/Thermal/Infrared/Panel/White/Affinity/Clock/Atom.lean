module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Clock.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evaluate both slopes of a Hellinger witness against one pair of tables. The reference and the observation kernel carry the same coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap.Arm (BondState)
open Exclusion.Delete.Single (continuous_likelihood likelihood_nonneg)
open Rewire (probability)
open Length (in_band)
open Scaling.Equator.Window.Ramp.Budget.Trial
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift (Pair Test)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock (Witness high low high_test low_test high_sub_low Spins)

namespace Clock

variable (β : Length.Band) {A B U V : Finset Site} {F G : Pair} {μ : Spatial.Law}
    {u : BondState A} {v : BondState B} {ε : ℝ}

theorem continuous_kernel (u : BondState A) : Continuous (kernel β u) :=
  continuous_likelihood _ u

theorem nonnegative (u : BondState A) (σ : Spins) : 0 ≤ kernel β u σ :=
  likelihood_nonneg (fun _ => (in_band β.property).1.le) u σ

def point (u : BondState A) (v : BondState B) (F : Pair) (p : Spins × Spins) :=
  kernel β u p.1 * kernel β v p.2 * F p.1 p.2

theorem continuous_point (u : BondState A) (v : BondState B)
    (hf : Continuous F.uncurry) : Continuous (point β u v F) :=
  (((continuous_kernel β u).comp continuous_fst).mul
    ((continuous_kernel β v).comp continuous_snd)).mul hf

theorem int_point (μ : Spatial.Law) (u : BondState A) (v : BondState B)
    (hf : Continuous F.uncurry) :
    Integrable (point β u v F) (μ.toMeasure.prod μ.toMeasure) :=
  (continuous_point β u v hf).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem separate_point (μ : Spatial.Law) (u : BondState A) (v : BondState B)
    (hf : Continuous F.uncurry) :
    separate β μ u v F = ∫ p, point β u v F p ∂μ.toMeasure.prod μ.toMeasure :=
  (integral_prod _ (int_point β μ u v hf)).symm

theorem int_coupled (μ : Spatial.Law) (u : BondState A) (v : BondState B)
    (hf : Continuous F.uncurry) :
    Integrable (fun σ => kernel β u σ * kernel β v σ * F σ σ) μ.toMeasure :=
  by
    have hd : Continuous (fun σ : Spins => F σ σ) :=
      hf.comp (show Continuous (fun σ : Spins => (σ,σ)) from continuous_id.prodMk continuous_id)
    exact Spatial.integrable μ (((continuous_kernel β u).mul (continuous_kernel β v)).mul hd)

theorem separate_one (μ : Spatial.Law) (u : BondState A) (v : BondState B) :
    separate β μ u v (fun _ _ => 1) = probability β μ u * probability β μ v := by
  simp only [separate,mul_one,integral_const_mul,integral_mul_const,Rewire.probability,kernel]

theorem coupled_bound (h : Test U V F) (hf : ∀ σ τ, F σ τ ≤ 1)
    (μ : Spatial.Law) (u : BondState A) (v : BondState B) :
    coupled β μ u v F ≤ coupled β μ u v (fun _ _ => 1) := by
  refine integral_mono (int_coupled β μ u v h.continuous)
    (int_coupled β μ u v (F := fun _ _ => 1) continuous_const) fun σ => ?_
  exact mul_le_mul_of_nonneg_left (hf σ σ) (mul_nonneg (nonnegative β _ _) (nonnegative β _ _))

theorem separate_bound (h : Test U V G) (hg : ∀ σ τ, G σ τ ≤ 1)
    (μ : Spatial.Law) (u : BondState A) (v : BondState B) :
    separate β μ u v G ≤ separate β μ u v (fun _ _ => 1) := by
  rw [separate_point β μ u v h.continuous,
    separate_point β μ u v (F := fun _ _ => 1) continuous_const]
  refine integral_mono (int_point β μ u v h.continuous)
    (int_point β μ u v (F := fun _ _ => 1) continuous_const) fun p => ?_
  exact mul_le_mul_of_nonneg_left (hg p.1 p.2) (mul_nonneg (nonnegative β _ _) (nonnegative β _ _))

theorem crude (h : Witness U V F G)
    (hm : coupled β μ u v (fun _ _ => 1) ≤ 2 * separate β μ u v (fun _ _ => 1)) :
    coupled β μ u v F + separate β μ u v G ≤ 3 * (probability β μ u * probability β μ v) := by
  refine (add_le_add ((coupled_bound β h.slope h.slope_le μ u v).trans hm)
    (separate_bound β h.intercept h.intercept_le μ u v)).trans_eq ?_
  rw [separate_one]
  ring

theorem split_slope (h : Test U V F) (μ : Spatial.Law) (u : BondState A) (v : BondState B) :
    coupled β μ u v F = coupled β μ u v (high F) - coupled β μ u v (low F) := by
  rw [coupled,coupled,coupled,← integral_sub (int_coupled β μ u v (high_test h).continuous)
    (int_coupled β μ u v (low_test h).continuous)]
  exact integral_congr_ae (ae_of_all _ fun σ => by dsimp only; rw [← mul_sub,high_sub_low])

theorem separate_line (h : Witness U V F G) (he : 0 ≤ ε)
    (μ : Spatial.Law) (u : BondState A) (v : BondState B) :
    (1+ε)*separate β μ u v (high F) - max (1-ε) 0 * separate β μ u v (low F) +
      separate β μ u v G ≤ ε^2 * separate β μ u v (fun _ _ => 1) := by
  have hi := (high_test h.slope).continuous
  have hj := (low_test h.slope).continuous
  have hp := (int_point β μ u v hi).const_mul (1+ε)
  have hq := (int_point β μ u v hj).const_mul (max (1-ε) 0)
  have hr := int_point β μ u v h.intercept.continuous
  have hs := (int_point β μ u v (F := fun _ _ => 1) continuous_const).const_mul (ε^2)
  rw [separate_point β μ u v hi,separate_point β μ u v hj,
    separate_point β μ u v h.intercept.continuous,
    separate_point β μ u v (F := fun _ _ => 1) continuous_const,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub hp hq,← integral_add (hp.sub' hq) hr]
  refine integral_mono ((hp.sub' hq).add hr) hs fun p => ?_
  have hm := mul_le_mul_of_nonneg_left (h.line he p.1 p.2)
    (mul_nonneg (nonnegative β u p.1) (nonnegative β v p.2))
  dsimp only [point]
  linarith only [hm]

theorem sharp (h : Witness U V F G) (he : 0 ≤ ε)
    (hc : ∀ H : Pair, Test U V H → (∀ σ τ, 0 ≤ H σ τ) →
      |coupled β μ u v H - separate β μ u v H| ≤ ε * separate β μ u v H) :
    coupled β μ u v F + separate β μ u v G ≤ ε^2 * (probability β μ u * probability β μ v) := by
  have hp := (abs_le.mp (hc _ (high_test h.slope) (fun _ _ => le_max_right ..))).2
  have hq := (abs_le.mp (hc _ (low_test h.slope) (fun _ _ => le_max_right ..))).1
  have hl : max (1-ε) 0 * separate β μ u v (low F) ≤ coupled β μ u v (low F) := by
    rcases le_total 0 (1-ε) with ht|ht
    · rw [max_eq_left ht]
      linarith only [hq]
    rw [max_eq_right ht,zero_mul]
    exact integral_nonneg fun σ => mul_nonneg
      (mul_nonneg (nonnegative β _ _) (nonnegative β _ _)) (le_max_right ..)
  rw [split_slope β h.slope,← separate_one β]
  linarith only [hl,hp,separate_line β h he μ u v]

end Clock

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity
end
