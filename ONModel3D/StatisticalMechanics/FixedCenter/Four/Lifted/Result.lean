module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.Transfer

/-! The untruncated single-node log gain has the same weighted mean
under the full mesh and the single-time tilt. Both products are integrable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted

open Finset MeasureTheory PhaseDiagram Four.Stream
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

open Filter

theorem transfer_id (ht : ∀ e, |2*t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) (j : Fin m) :
    Integrable (fun ω => G.ratio Δ t (G.path Δ ω) * G.gain t (Polar.time Δ j) (now ω (j.val+1)))
      (G.law m Δ) ∧
    Integrable (fun x => Real.exp (G.gain t (Polar.time Δ j) x) * G.gain t (Polar.time Δ j) x)
      (G.snap (Polar.time Δ j)) ∧
    (∫ ω, G.ratio Δ t (G.path Δ ω) * G.gain t (Polar.time Δ j) (now ω (j.val+1)) ∂G.law m Δ) =
      ∫ x, Real.exp (G.gain t (Polar.time Δ j) x) * G.gain t (Polar.time Δ j) x
        ∂G.snap (Polar.time Δ j) := by
  have hs := Convert.time_pos hΔ j
  have hm := measurable_gain G t hs
  have hl := integrable_record_product G t ht hΔ hb j
  have hr := integrable_gain_product G t ht hs (Endpoint.time_small zero_le_one hΔ hb j)
  refine ⟨hl,hr,?_⟩
  have left := clipped_limit
    (Y := fun ω : World N V E m => G.ratio Δ t (G.path Δ ω))
    (F := fun ω => G.gain t (Polar.time Δ j) (now ω (j.val+1)))
    ((measurable_ratio G t m Δ).comp (Convert.continuous_path G m Δ).measurable)
    (hm.comp (Convert.now_preserving G hΔ j).measurable)
    (fun _ => gain_nonneg G t hs _) hl
  have right := clipped_limit (Y := fun x => Real.exp (G.gain t (Polar.time Δ j) x))
    hm.exp hm (gain_nonneg G t hs) hr
  refine tendsto_nhds_unique left (right.congr' (Eventually.of_forall fun n => ?_))
  exact (transfer_gain G t (half_field t ht) hΔ hb j
    (measurable_clipped n) (clipped_le n)).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted
end
