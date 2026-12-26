module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Return.Table

/-! The first marginal of the joint experiment gives exactly the
normalized expectation in the original tilt for visible spin tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Return

open MeasureTheory Four.Stream
open Five.Exchange (Cost expect)
open Large.Plane (Visible)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] {m : ℕ}
  {G : Graph N V E} {v : E → ℝ} {Δ C K R D : ℝ} {F : (V → Spin N) → ℝ}

omit [Fintype E] in
theorem integrable_spin {μ : Measure (World N V E m)} [IsFiniteMeasure μ]
    (hc : Continuous F) : Integrable (fun ω => F ω.1.1) μ := by
  obtain ⟨L,hL⟩ := Moderate.Record.exists_bound hc
  exact (integrable_const L).mono' (hc.measurable.comp measurable_fst.fst).aestronglyMeasurable
    (ae_of_all _ fun ω => hL ω.1.1)

theorem normalized (h : Resample.Valid G v m Δ C R)
    (hc : Continuous F) (ha : Visible G.axes.ab F) (hb : Visible G.axes.cd F) :
    Integrable (fun ω => F ω.1.1) (Tilted.law G v m Δ) ∧
    (∫ ω, F ω.1.1 ∂Tilted.law G v m Δ) = expect G.H (Tilted.original G v) F := by
  have := h.tilted
  refine ⟨integrable_spin hc, ?_⟩
  rw [Tilted.integral_div G v h.size,
    Tilted.path G v h.size (Endpoint.integrable_boost G h.half h.size h.short) hc ha hb]
  rfl

variable [DecidableEq E]

theorem initial (h : Resample.Valid G v m Δ C R) (K : ℝ) (hc : Continuous F)
    (ha : Visible G.axes.ab F) (hb : Visible G.axes.cd F) :
    Integrable (fun z => F z.1.1.1) (Resample.joint G v m Δ C K R) ∧
    (∫ z, F z.1.1.1 ∂Resample.joint G v m Δ C K R) = expect G.H (Tilted.original G v) F := by
  obtain ⟨hi,he⟩ := normalized h hc ha hb
  have hp := h.first K
  refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
  rw [← he, ← hp.map_eq, integral_map hp.measurable.aemeasurable
    (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)]

variable [DecidableEq V]

theorem initial_price (h : Resample.Valid G v m Δ C R) (K : ℝ) (A : Cost N D) (l : ℕ) (t : ℝ) :
    Integrable (fun z => price G v A l t z.1.1.1) (Resample.joint G v m Δ C K R) ∧
    (∫ z, price G v A l t z.1.1.1 ∂Resample.joint G v m Δ C K R) =
      expect G.H (Tilted.original G v) (price G v A l t) :=
  initial h K (continuous_price G v A l t) (visible_first G v A l t) (visible_second G v A l t)

theorem integrable (h : Resample.Valid G v m Δ C R) (K : ℝ) (u : E → ℝ) :
    Integrable (fun ω => Real.log (Tilted.original G u (Rotation.world G (Real.pi/2) ω).1.1))
      (Resample.law G v m Δ C K R) := by
  have := h.probability K
  have hs : Continuous (Rotation.swing G (Real.pi/2)) :=
    (Rotation.continuous_swing G).comp (continuous_const.prodMk continuous_id)
  exact integrable_spin (((Tilted.continuous_original G u).log
    (fun σ => (Tilted.original_pos G u σ).ne')).comp hs)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Return
end
