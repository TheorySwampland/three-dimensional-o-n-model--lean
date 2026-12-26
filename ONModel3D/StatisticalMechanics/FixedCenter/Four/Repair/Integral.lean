module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair.Moment
import Mathlib.Tactic

/-! Integrability of the post-replacement observation follows
from the resampling square estimate and the exponential moment
in the ordinary scene. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair

open MeasureTheory Finset
open Four.Stream
open Leaf (Side)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
  {G : Graph N V E} {m : ℕ} {Δ C K R τ a : ℝ} {t : E → ℝ}

theorem integrable (h : Resample.Valid G t m Δ C R) (hd : Fill.Degree G) (K : ℝ) (j : Fin m) :
    Integrable (fun ω => G.gain t (Polar.time Δ j) (now ω (j.val+1)))
      (Resample.law G t m Δ C K R) := by
  have hs := Convert.time_pos h.size j
  have he := Convert.now_preserving G h.size j
  have hm := (Lifted.measurable_gain G t hs).comp he.measurable
  have hi := he.integrable_comp_of_integrable (Lifted.integrable_gain_sq G t hs
    (Endpoint.integrable_sceneBoost G h.field hs (Endpoint.time_small zero_le_one h.size h.short j)))
  refine (h.square hd K hm (hi.mono_nonneg (hm.pow_const (2 : ℕ)).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun ω => ?_))).1
  exact pow_le_pow_left₀ (Lifted.gain_nonneg G t hs _) ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _

omit [DecidableEq V] in
theorem before (h : Resample.Valid G t m Δ C R) (K : ℝ) (j : Fin m) :
    Integrable (fun z => reading G t Δ j z.1) (Resample.joint G t m Δ C K R) ∧
    Tilted.gain G t ≤ ∫ z, reading G t Δ j z.1 ∂Resample.joint G t m Δ C K R := by
  obtain ⟨hi,he⟩ := Tilted.first G h.field h.size h.short j
  exact ⟨(h.first K).integrable_comp_of_integrable hi, he.trans_eq (transfer (h.first K) hi).symm⟩

theorem after (h : Resample.Valid G t m Δ C R) (hd : Fill.Degree G) (K : ℝ) (j : Fin m) :
    Integrable (fun z => reading G t Δ j (Reload.out G z)) (Resample.joint G t m Δ C K R) ∧
    (∫ z, reading G t Δ j (Reload.out G z) ∂Resample.joint G t m Δ C K R) =
    ∫ ω, reading G t Δ j ω ∂Resample.law G t m Δ C K R := by
  have ho := Resample.Valid.out G t m Δ C K R
  have hi := integrable h hd K j
  exact ⟨ho.integrable_comp_of_integrable hi, transfer ho hi⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair
end
