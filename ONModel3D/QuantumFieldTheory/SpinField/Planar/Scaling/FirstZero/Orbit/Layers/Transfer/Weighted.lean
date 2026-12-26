module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Transfer.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Transfer.Weighted
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

/-! Normalize the moving legs by their kernels before subtracting
a reference value, which may itself depend on the stage. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter
open Return (Tail)
open Cloud (Stage)
open NonGaussian.Harmonic.Spatial (point)
open Collision.Lower (zone short sum_short sum_double)
open scoped Topology

variable (U : Tail) {Δ s r M : ℝ} {c : Stage → ℝ}

/-- The reference term is constant in the sampled site but may vary
with the stage. It remains outside the unnormalized short window. -/
theorem weighted_le {F : Stage → Site → ℝ} (hr : 0 < r)
    (he : ∀ x ∈ (zone Δ r).region, ∀ i : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
      ∀ᶠ a in (stage U : Filter Stage),
        |F a (i a) / powerKernel Δ 0 (point a.2 (i a)) - c a| ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage), |Cloud.sum (short Δ r a) (F a) - c a| ≤ M := by
  have ht := avg_le U (Δ := Δ) (M := M)
    (F := fun a i => F a i / powerKernel Δ 0 (point a.2 i) - c a) hr he
  simpa only [sum_short, Ring.avg_sub, Ring.avg_const] using ht

theorem double_weighted_le {F : Stage → Site → Site → ℝ} (hs : 0 < s) (hr : 0 < r)
    (he : ∀ x ∈ (zone Δ s).region, ∀ y ∈ (zone Δ r).region, ∀ i j : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
      Tendsto (fun a => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y) →
      ∀ᶠ a in (stage U : Filter Stage),
        |F a (i a) (j a) / powerKernel Δ 0 (point a.2 (i a)) /
          powerKernel Δ 0 (point a.2 (j a)) - c a| ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage),
      |Cloud.sum (short Δ s a) (fun i => Cloud.sum (short Δ r a) (F a i)) - c a| ≤ M := by
  have ht := double_avg_le U (Δ := Δ) (M := M)
    (F := fun a i j => F a i j / powerKernel Δ 0 (point a.2 i) /
      powerKernel Δ 0 (point a.2 j) - c a) hs hr he
  simpa only [sum_double, Ring.avg_sub, Ring.avg_const] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
