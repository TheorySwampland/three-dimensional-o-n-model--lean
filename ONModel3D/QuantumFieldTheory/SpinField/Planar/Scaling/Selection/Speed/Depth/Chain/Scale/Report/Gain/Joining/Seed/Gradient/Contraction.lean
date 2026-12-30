module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Excise.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Limit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Deleting one site costs at most twice the first moment for every strictly positive letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {f : ∀ t, Word A t → ℝ} {i : Site}
    {L M m n R N r k C₀ L₀ : ℕ} {c d D K κ η : ℝ}

open Reference.LocalTest (condition puncture window puncture_mono window_mono puncture_sup)
open Submodule

theorem condition_first (hp : ∀ V x, 0 < entries p V x) (i : Site) (F : Hilbert p) :
    lpNorm (condition p i F) 1 p.toMeasure ≤ lpNorm F 1 p.toMeasure := by
  have ht := starProjection_tendsto_closure_iSup (fun n => window p (puncture i n))
    (fun _ _ hm => window_mono (puncture_mono i hm)) F
  simp only [window_localize hp,puncture_sup] at ht
  change Tendsto (fun n => (Hilbert.sample p hp).localize (puncture i n) F)
    atTop (𝓝 (condition p i F)) at ht
  have hh := tendstoInMeasure_of_tendsto_Lp ht
  have h₁ := ((Lp.memLp F).mono_exponent one_le_two).eLpNorm_ne_top
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  refine ENNReal.toReal_mono h₁ (eLpNorm_le_of_tendstoInMeasure ?_ hh
    (fun _ => (Lp.memLp _).aestronglyMeasurable))
  refine .of_forall fun j => ?_
  simpa only [Nat.cast_one] using (Transport.localize_moment hp (puncture i j) F 1 le_rfl)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem first_sub (F G : Hilbert p) :
    lpNorm (F-G : Hilbert p) 1 p.toMeasure ≤ lpNorm F 1 p.toMeasure + lpNorm G 1 p.toMeasure := by
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_sub F G),toReal_eLpNorm]
  exact lpNorm_sub_le ((Lp.memLp F).mono_exponent one_le_two) le_rfl

theorem difference_first (hp : ∀ V x, 0 < entries p V x) (i : Site) (F : Hilbert p) :
    lpNorm (Layer.difference p i F) 1 p.toMeasure ≤ 2*lpNorm F 1 p.toMeasure := by
  rw [two_mul]
  exact (first_sub F (condition p i F)).trans (add_le_add le_rfl (condition_first hp i F))

omit [Fintype A] [MeasurableSingletonClass A] in
theorem first_le (F : Hilbert p) : lpNorm F 1 p.toMeasure ≤ ‖F‖ := by
  rw [← toReal_eLpNorm,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp F).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem vanish {u : ℕ → Hilbert p} {Z : Hilbert p} {e : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 Z)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, lpNorm (u n) 1 p.toMeasure ≤ e n) : Z = 0 := by
  have hv := he.add (tendsto_iff_dist_tendsto_zero.mp hu)
  rw [zero_add] at hv
  have h₀ : lpNorm Z 1 p.toMeasure ≤ 0 := by
    refine ge_of_tendsto hv ?_
    filter_upwards [h] with n hn
    have hh := first_sub (u n) (u n-Z)
    rw [sub_sub_cancel] at hh
    exact hh.trans (add_le_add hn ((first_le _).trans_eq (dist_eq_norm _ _).symm))
  have hz := (lpNorm_eq_zero ((Lp.memLp Z).mono_exponent one_le_two) one_ne_zero).mp
    (le_antisymm h₀ lpNorm_nonneg)
  exact Lp.ext (hz.trans (Lp.coeFn_zero _ _ _).symm)

end Seed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
