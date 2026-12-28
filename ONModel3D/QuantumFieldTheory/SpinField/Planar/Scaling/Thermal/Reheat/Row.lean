module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Dimension

/-! Endpoint ratios on the original heated rows. Every magnification is
read from the same state as its denominator. No new subsequence is
needed for another positive distance or a different choice of exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open Critical.Interaction (Scales)
open Infrared (zoom)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {P Q Y : FieldLaw 2}
  {G : ℝ → ℝ} {η c C t : ℝ} {s : ℕ → ℝ} {v : ℕ → ℕ}
  {hS : IsRawField S} {h : HeatedLimit ν S p T q u Q P} {hs : ∀ i, 0 < s i}

theorem Diagonal.axis (d : Diagonal hS h hs G v Y) (ho : Orbit P G η)
    (hg : Growth η c C) (hc : 0 < c) (ht : 0 < t) :
    Tendsto (fun i => value ν S p T q (u (v i)) (h.pos (v i)) (t * s i) / G (s i))
      atTop (𝓝 (profile Y t)) := by
  refine ((d.realization ho.strict.positive).axis hS hg ho.strict.gap hc ht).congr fun i => ?_
  rw [observation, zoomUnit_sq, div_mul_eq_mul_div, value, row]
  simp only [distance, zoomMesh, Dilation.mesh, reciprocal, mul_inv, inv_inv, mul_assoc]

theorem Diagonal.ratio (d : Diagonal hS h hs G v Y) (ho : Orbit P G η)
    (hg : Growth η c C) (hc : 0 < c) (ht : 0 < t) :
    Tendsto (fun i =>
      axial (row T q (u (v i))) ⌊t * s i * (u (v i) : ℝ)⌋₊ /
      axial (row T q (u (v i))) ⌊s i * (u (v i) : ℝ)⌋₊) atTop (𝓝 (profile Y t)) := by
  have hlim := (d.axis ho hg hc ht).div d.unit one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr fun i => ?_
  rw [Pi.div_apply, div_div_div_cancel_right₀ (ho.strict.positive _ (hs i)).ne', value, value,
    mul_div_mul_left _ _ (pow_pos (probeUnit ν S p (reciprocal _ (h.pos (v i)))).property 2).ne']

/-- Every fixed-scale law in the cluster has a common array of row
thresholds. Beyond them the magnetic normalization and all axial
ratios hold together with joint moment convergence. -/
theorem Orbit.common_rows (ho : Orbit P G η)
    (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G) (hg : Growth η c C) (hc : 0 < c)
    (hs : ∀ i, 0 < s i) (hu : Tendsto s atTop atTop)
    (hy : Tendsto (zoom P G ∘ s) atTop (𝓝 Y)) :
    ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ j in atTop, good i j) ∧
      ∀ v : ℕ → ℕ, (∀ i, good i (v i)) → Diagonal hS h hs G v Y ∧
      ∀ Δ, Scales Y Δ → ∀ t > (0 : ℝ),
        Tendsto (fun i =>
          axial (row T q (u (v i))) ⌊t * s i * (u (v i) : ℝ)⌋₊ /
          axial (row T q (u (v i))) ⌊s i * (u (v i) : ℝ)⌋₊) atTop (𝓝 (t ^ (-2 * Δ))) := by
  obtain ⟨good, he, hd⟩ := zoom_diagonal hS h hT hq hz hl hg ho.strict.gap hc
    ho.strict.positive hs hy
  refine ⟨good, he, fun v hv => ⟨hd v hv, ?_⟩⟩
  intro Δ hΔ t ht
  rw [← ho.power ⟨s, hu, hy⟩ hΔ t ht]
  exact (hd v hv).ratio ho hg hc ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
