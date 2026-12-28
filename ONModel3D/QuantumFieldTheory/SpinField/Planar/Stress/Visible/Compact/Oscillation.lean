module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Smooth.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Diagonal

/-!
# Asymptotic continuity of a lattice reading

For two nearby grid points in a fixed physical neighborhood the same
chart applies. The two nodal errors vanish, and the variation within
the complex ball is controlled by its distance estimate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical Filter QFTInfra.Foundation Metric
open Construction Construction.Difference
open scoped Topology ContDiff


variable {m : ℕ} {a : ℕ → Spacing} {F : ℕ → (Fin m → Site) → ℝ}
    {y : Config 2 m}

theorem offset_le_dist (b : Spacing) (x z : Fin m → Site) :
    ‖offsetPoint b (z - x)‖ ≤ dist (position b ∘ z) (position b ∘ x) := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun d => ?_
  let v := position b ∘ z - position b ∘ x
  have he : offsetPoint b (z - x) i d = ((v i d : ℝ) : ℂ) := by
    simp [v, offsetPoint, position, mul_sub]
  rw [he, Complex.norm_real]
  exact (norm_le_pi_norm (v i) d).trans (norm_le_pi_norm v i)

theorem chart_distance {b : Spacing} {H : (Fin m → Site) → ℝ} {x z : Fin m → Site}
    {R M ε : ℝ} (hh : HasChart b H x R M ε) (hR : 0 < R) (hM : 0 ≤ M)
    (hd : dist (position b ∘ z) (position b ∘ x) < R / 2) :
    dist (H z) (H x) ≤ ε + (2 * M / (R / 2)) * dist (position b ∘ z) (position b ∘ x) + ε := by
  obtain ⟨P, hP, hb, he⟩ := hh
  let w := offsetPoint b (z - x)
  have hw := (offset_le_dist b x z).trans_lt hd
  have hw' : w ∈ ball 0 R := mem_ball_zero_iff.mpr (hw.trans (half_lt_self hR))
  have h₁ := he (z - x) hw'
  rw [add_sub_cancel] at h₁
  have h₂ := he 0 (by rw [offsetPoint_zero]; exact mem_ball_self hR)
  rw [add_zero, offsetPoint_zero] at h₂
  have h₃ := chart_variation (x := 0) (y := w) hP hb
    (by rw [norm_zero]; exact (half_pos hR).le) (by rw [dist_zero_right]; exact hw)
  rw [dist_zero_right] at h₃
  rw [dist_eq_norm, ← Complex.norm_real, Complex.ofReal_sub, ← dist_eq_norm]
  refine (dist_triangle4 _ (P w) (P 0) _).trans ?_
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (offset_le_dist b x z) (by positivity))
  rw [dist_comm (P 0), dist_eq_norm, dist_eq_norm (H x : ℂ)]
  exact add_le_add (add_le_add h₁ h₄) h₂

theorem oscillation (h : HasCharts a F) (hy : Function.Injective y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ x z : Fin m → Site,
      dist (position (a k) ∘ x) y < δ → dist (position (a k) ∘ z) y < δ →
        dist (F k x) (F k z) < ε := by
  obtain ⟨s, hs, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_injective_config m).mem_nhds hy)
  obtain ⟨R, M, e, hR, hM, he, hc⟩ :=
    h _ (isCompact_closedBall y s) (fun _ hy' => hsub hy')
  have he' : Tendsto e atTop (𝓝 0) := by simpa only [pow_zero, one_mul] using he 0
  let C := 2 * M / (R / 2)
  have hC : 0 ≤ C := by unfold C; positivity
  let δ := min s (min (R / 4) (ε / (4 * (C + 1))))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδs : δ ≤ s := min_le_left _ _
  have hδr : δ ≤ R / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ * (4 * (C + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hc, he'.eventually_lt_const (by positivity : 0 < ε / 4)] with k hk hke
  intro x z hx hz
  have hd := (dist_triangle_right (position (a k) ∘ x) (position (a k) ∘ z) y).trans_lt
    (add_lt_add hx hz)
  have hchart := hk z (mem_closedBall.mpr (hz.le.trans hδs))
  have h₀ := chart_distance (z := x) hchart hR hM (by linarith only [hd, hδr])
  have hbound := mul_le_mul_of_nonneg_left hd.le hC
  exact h₀.trans_lt (by unfold C at *; linarith only [hbound, hke, hδc, hδ])

/-- Restriction to any cofinal index map preserves all the chart bounds. -/
theorem reindex_charts (h : HasCharts a F) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    HasCharts (a ∘ φ) (F ∘ φ) := by
  intro L hL hi
  obtain ⟨R, M, e, hR, hM, he, hc⟩ := h L hL hi
  exact ⟨R, M, e ∘ φ, hR, hM, fun m => (he m).comp hφ, hφ.eventually hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
