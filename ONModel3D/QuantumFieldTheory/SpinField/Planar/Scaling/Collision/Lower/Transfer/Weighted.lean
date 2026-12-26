module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Transfer.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

/-! The shape of each short window is exactly the inverse kernel.
A reference value is subtracted only after this normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter
open Cloud (Stage cluster)
open NonGaussian.Harmonic.Spatial (point)
open Collision.Ring (avg Zone)
open scoped Topology

theorem sum_short_at (Γ : Ring.Gauge) (r : ℝ) (a : Stage) (f : Site → ℝ) :
    Cloud.sum (shortAt Γ r a) f =
      avg a.2 (zoneAt Γ r).center (zoneAt Γ r).width
        (fun i => f i / Γ.kernel 0 (point a.2 i)) := by
  rw [shortAt, sum_window, Zone.sum]
  simp only [zoneAt, Ring.Gauge.shell, div_eq_inv_mul]

theorem sum_short (Δ r : ℝ) (a : Stage) (f : Site → ℝ) :
    Cloud.sum (short Δ r a) f =
      avg a.2 (zone Δ r).center (zone Δ r).width
        (fun i => f i / powerKernel Δ 0 (point a.2 i)) :=
  sum_short_at (Ring.homogeneous Δ) r a f

theorem sum_double_at (Γ : Ring.Gauge) (s r : ℝ) (a : Stage) (f : Site → Site → ℝ) :
    Cloud.sum (shortAt Γ s a) (fun i => Cloud.sum (shortAt Γ r a) (f i)) =
      avg a.2 (zoneAt Γ s).center (zoneAt Γ s).width (fun i =>
        avg a.2 (zoneAt Γ r).center (zoneAt Γ r).width (fun j =>
          f i j / Γ.kernel 0 (point a.2 i) / Γ.kernel 0 (point a.2 j))) := by
  rw [sum_short_at]
  refine congrArg (avg a.2 (zoneAt Γ s).center (zoneAt Γ s).width) (funext fun i => ?_)
  rw [sum_short_at, div_eq_mul_inv, ← Ring.avg_mul]
  exact congrArg (avg a.2 (zoneAt Γ r).center (zoneAt Γ r).width)
    (funext fun j => by simp only [div_eq_mul_inv]; ring)

theorem sum_double (Δ s r : ℝ) (a : Stage) (f : Site → Site → ℝ) :
    Cloud.sum (short Δ s a) (fun i => Cloud.sum (short Δ r a) (f i)) =
      avg a.2 (zone Δ s).center (zone Δ s).width (fun i =>
        avg a.2 (zone Δ r).center (zone Δ r).width (fun j =>
          f i j / powerKernel Δ 0 (point a.2 i) / powerKernel Δ 0 (point a.2 j))) :=
  sum_double_at (Ring.homogeneous Δ) s r a f

variable {Δ s r M : ℝ} {c : Stage → ℝ}

/-- The reference term is constant in the sampled site but may vary
with the stage. It remains outside the unnormalized short window. -/
theorem weighted_le {F : Stage → Site → ℝ} (hr : 0 < r)
    (he : ∀ x ∈ (zone Δ r).region, ∀ i : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x) →
      ∀ᶠ a in (cluster : Filter Stage),
        |F a (i a) / powerKernel Δ 0 (point a.2 (i a)) - c a| ≤ M) :
    ∀ᶠ a in (cluster : Filter Stage), |Cloud.sum (short Δ r a) (F a) - c a| ≤ M := by
  have ht := avg_le (Δ := Δ) (M := M)
    (F := fun a i => F a i / powerKernel Δ 0 (point a.2 i) - c a) hr he
  simpa only [sum_short, Ring.avg_sub, Ring.avg_const] using ht

theorem double_weighted_le {F : Stage → Site → Site → ℝ} (hs : 0 < s) (hr : 0 < r)
    (he : ∀ x ∈ (zone Δ s).region, ∀ y ∈ (zone Δ r).region, ∀ i j : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x) →
      Tendsto (fun a => point a.2 (j a)) (cluster : Filter Stage) (𝓝 y) →
      ∀ᶠ a in (cluster : Filter Stage),
        |F a (i a) (j a) / powerKernel Δ 0 (point a.2 (i a)) /
          powerKernel Δ 0 (point a.2 (j a)) - c a| ≤ M) :
    ∀ᶠ a in (cluster : Filter Stage),
      |Cloud.sum (short Δ s a) (fun i => Cloud.sum (short Δ r a) (F a i)) - c a| ≤ M := by
  have ht := double_avg_le (Δ := Δ) (M := M)
    (F := fun a i j => F a i j / powerKernel Δ 0 (point a.2 i) /
      powerKernel Δ 0 (point a.2 j) - c a) hs hr he
  simpa only [sum_double, Ring.avg_sub, Ring.avg_const] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
