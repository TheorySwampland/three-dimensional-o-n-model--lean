module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radial.Estimate

/-! Keep the single-shoulder and polygon comparisons when choosing
the ordered radial representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Slide.DiagonalLaw

open Radial

variable {d X : ℝ → ℝ} {L Φ g : ℝ → ℝ → ℝ} {B u : ℝ} {b : ℕ → ℝ}

theorem shortfall_eq (h : DiagonalLaw d Φ g B) (hu : u ∈ Ioc 0 B)
    (f : ℝ → ℝ) (a : ℕ) (t : ℝ) :
    shortfall a f (fun s => ordered d Φ u (t + s)) =
      shortfall a f (fun s => g u (t + s)) := by
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h.shift hu t] with s hs
  rw [hs]

theorem signed_eq (h : DiagonalLaw d Φ g B) (hu : u ∈ Ioc 0 B)
    (f : ℝ → ℝ) (a : ℕ) (t : ℝ) :
    signed a (fun s => ordered d Φ u (t + s)) f =
      signed a (fun s => g u (t + s)) f := by
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h.shift hu t] with s hs
  rw [hs]

/-- Transfer the two opposing inequalities one angle at a time.
There is no need for a single null set working at all real angles. -/
theorem estimate (h : DiagonalLaw d Φ g B) (hb : Aperture b B)
    (arm : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ t a, IntegrableOn (armDifference L X v t) (band a))
    (radial : ∀ u ∈ Ioc 0 B, ∀ t a, IntegrableOn (fun s => g u (t + s)) (band a))
    (hard : ∀ a, ∃ (D : ℝ) (u : ℕ → ℝ → ℝ),
    (∀ j s, 0 ≤ u j s) ∧
    (∀ m : ℕ, ∀ s, ∑ j ∈ Finset.range m, u j s ≤ D * (1 + Real.log ((m : ℝ) + 1))) ∧
    ∀ᶠ j in atTop, ∀ s,
      shortfall a (armDifference L X (b j ^ (1 / 16 : ℝ)) s)
        (fun r => g (b j) (s + r)) ≤ D * b j ^ (1 / 32 : ℝ) + 4 * u j s)
    (polygon : ∀ a, ∃ D : ℝ, ∀ᶠ k : ℕ in atTop, ∀ s v : ℝ,
    0 < v → v ≤ (Real.pi / k) ^ 8 →
      signed a (fun r => g (Real.pi / k) (s + r)) (armDifference L X v s) ≤
        D * Real.sqrt (Real.pi / k)) :
    Estimate L X (ordered d Φ) b B := by
  refine ⟨hb, h.order, arm, ?_, ?_, ?_⟩
  · intro r hr t a
    exact (radial r hr t a).congr (ae_restrict_of_ae (h.shift hr t))
  · intro a
    obtain ⟨C, u, hu, hs, hh⟩ := hard a
    refine ⟨C, u, hu, hs, ?_⟩
    filter_upwards [hh] with j hj s
    rw [h.shortfall_eq (hb.valid j)]
    exact hj s
  · intro a
    obtain ⟨C, hc⟩ := polygon a
    have hB := (hb.valid 0).1.trans_le (hb.valid 0).2
    have hl : Tendsto (fun j : ℕ => Real.pi / (j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine ⟨C, ?_⟩
    filter_upwards [hc, hl.eventually_le_const hB, eventually_gt_atTop 0]
      with k hk hle hp s v hv hv'
    have hmem : Real.pi / k ∈ Ioc (0 : ℝ) B :=
      ⟨div_pos Real.pi_pos (Nat.cast_pos.mpr hp), hle⟩
    rw [h.signed_eq hmem]
    exact hk s v hv hv'

end Slide.DiagonalLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
