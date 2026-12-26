module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Transfer.Weighted

/-! Transfer a pointwise comparison to one or two short probability
averages after restoring the inverse-kernel shape of each leg. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter
open Cloud (Stage cluster atom)
open Replica.Free (Dose)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

variable {Δ s r M c : ℝ}

theorem short_sub_le {F : Stage → Dose → ℝ} (hr : 0 < r)
    (hl : ∀ a v, F a v = Cloud.sum v (fun i => F a (atom i)))
    (he : ∀ x ∈ (zone Δ r).region, ∀ i : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x) →
      ∀ᶠ a in (cluster : Filter Stage),
        |F a (atom (i a)) / powerKernel Δ 0 (point a.2 (i a)) - c| ≤ M) :
    ∀ᶠ a in (cluster : Filter Stage), |F a (short Δ r a) - c| ≤ M := by
  filter_upwards [weighted_le (Δ := Δ) (c := fun _ => c)
    (F := fun a i => F a (atom i)) hr he] with a ha
  rw [hl]
  exact ha

theorem short_le {F : Stage → Dose → ℝ} (hr : 0 < r)
    (hl : ∀ a v, F a v = Cloud.sum v (fun i => F a (atom i)))
    (he : ∀ x ∈ (zone Δ r).region, ∀ i : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x) →
      ∀ᶠ a in (cluster : Filter Stage),
        |F a (atom (i a)) / powerKernel Δ 0 (point a.2 (i a))| ≤ M) :
    ∀ᶠ a in (cluster : Filter Stage), |F a (short Δ r a)| ≤ M := by
  simpa only [sub_zero] using short_sub_le (Δ := Δ) (F := F) (c := 0) (M := M) hr hl
    (by simpa only [sub_zero] using he)

theorem double_sub_le {F : Stage → Dose → Dose → ℝ} (hs : 0 < s) (hr : 0 < r)
    (hl : ∀ a u v, F a u v = Cloud.sum u (fun i => Cloud.sum v (fun j => F a (atom i) (atom j))))
    (he : ∀ x ∈ (zone Δ s).region, ∀ y ∈ (zone Δ r).region, ∀ i j : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x) →
      Tendsto (fun a => point a.2 (j a)) (cluster : Filter Stage) (𝓝 y) →
      ∀ᶠ a in (cluster : Filter Stage),
        |F a (atom (i a)) (atom (j a)) / powerKernel Δ 0 (point a.2 (i a)) /
          powerKernel Δ 0 (point a.2 (j a)) - c| ≤ M) :
    ∀ᶠ a in (cluster : Filter Stage), |F a (short Δ s a) (short Δ r a) - c| ≤ M := by
  filter_upwards [double_weighted_le (Δ := Δ) (c := fun _ => c)
    (F := fun a i j => F a (atom i) (atom j)) hs hr he] with a ha
  rw [hl]
  exact ha

theorem double_le {F : Stage → Dose → Dose → ℝ} (hs : 0 < s) (hr : 0 < r)
    (hl : ∀ a u v, F a u v = Cloud.sum u (fun i => Cloud.sum v (fun j => F a (atom i) (atom j))))
    (he : ∀ x ∈ (zone Δ s).region, ∀ y ∈ (zone Δ r).region, ∀ i j : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x) →
      Tendsto (fun a => point a.2 (j a)) (cluster : Filter Stage) (𝓝 y) →
      ∀ᶠ a in (cluster : Filter Stage),
        |F a (atom (i a)) (atom (j a)) / powerKernel Δ 0 (point a.2 (i a)) /
          powerKernel Δ 0 (point a.2 (j a))| ≤ M) :
    ∀ᶠ a in (cluster : Filter Stage), |F a (short Δ s a) (short Δ r a)| ≤ M := by
  simpa only [sub_zero] using double_sub_le (Δ := Δ) (F := F) (c := 0) (M := M) hs hr hl
    (by simpa only [sub_zero] using he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
