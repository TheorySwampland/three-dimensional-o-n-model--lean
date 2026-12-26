module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Transfer.Weighted

/-! Transfer atom bounds to short legs on a prescribed dyadic tail.
The atom expansions themselves are unchanged by the choice of tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter
open Return (Tail)
open Cloud (Stage atom)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Dose)
open Collision.Lower (zone zoneAt short shortAt)
open scoped Topology

variable (U : Tail) {Γ : Ring.Gauge} {Δ s r M c : ℝ}

theorem short_sub_le_at {F : Stage → Dose → ℝ} (hr : 0 < r)
    (hl : ∀ a v, F a v = Cloud.sum v (fun i => F a (atom i)))
    (he : ∀ x ∈ (zoneAt Γ r).region, ∀ i : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
      ∀ᶠ a in (stage U : Filter Stage),
        |F a (atom (i a)) / Γ.kernel 0 (point a.2 (i a)) - c| ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage), |F a (shortAt Γ r a) - c| ≤ M := by
  filter_upwards [weighted_le_at U (Γ := Γ) (c := fun _ => c)
    (F := fun a i => F a (atom i)) hr he] with a ha
  rw [hl]
  exact ha

theorem short_le_at {F : Stage → Dose → ℝ} (hr : 0 < r)
    (hl : ∀ a v, F a v = Cloud.sum v (fun i => F a (atom i)))
    (he : ∀ x ∈ (zoneAt Γ r).region, ∀ i : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
      ∀ᶠ a in (stage U : Filter Stage),
        |F a (atom (i a)) / Γ.kernel 0 (point a.2 (i a))| ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage), |F a (shortAt Γ r a)| ≤ M := by
  simpa only [sub_zero] using short_sub_le_at U (Γ := Γ) (F := F) (c := 0) (M := M) hr hl
    (by simpa only [sub_zero] using he)

theorem double_sub_le_at {F : Stage → Dose → Dose → ℝ} (hs : 0 < s) (hr : 0 < r)
    (hl : ∀ a u v, F a u v = Cloud.sum u (fun i => Cloud.sum v (fun j => F a (atom i) (atom j))))
    (he : ∀ x ∈ (zoneAt Γ s).region, ∀ y ∈ (zoneAt Γ r).region, ∀ i j : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
      Tendsto (fun a => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y) →
      ∀ᶠ a in (stage U : Filter Stage),
        |F a (atom (i a)) (atom (j a)) / Γ.kernel 0 (point a.2 (i a)) /
          Γ.kernel 0 (point a.2 (j a)) - c| ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage), |F a (shortAt Γ s a) (shortAt Γ r a) - c| ≤ M := by
  filter_upwards [double_weighted_le_at U (Γ := Γ) (c := fun _ => c)
    (F := fun a i j => F a (atom i) (atom j)) hs hr he] with a ha
  rw [hl]
  exact ha

theorem double_le_at {F : Stage → Dose → Dose → ℝ} (hs : 0 < s) (hr : 0 < r)
    (hl : ∀ a u v, F a u v = Cloud.sum u (fun i => Cloud.sum v (fun j => F a (atom i) (atom j))))
    (he : ∀ x ∈ (zoneAt Γ s).region, ∀ y ∈ (zoneAt Γ r).region, ∀ i j : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
      Tendsto (fun a => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y) →
      ∀ᶠ a in (stage U : Filter Stage),
        |F a (atom (i a)) (atom (j a)) / Γ.kernel 0 (point a.2 (i a)) /
          Γ.kernel 0 (point a.2 (j a))| ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage), |F a (shortAt Γ s a) (shortAt Γ r a)| ≤ M := by
  simpa only [sub_zero] using double_sub_le_at U (Γ := Γ) (F := F) (c := 0) (M := M) hs hr hl
    (by simpa only [sub_zero] using he)

theorem short_sub_le {F : Stage → Dose → ℝ} (hr : 0 < r)
    (hl : ∀ a v, F a v = Cloud.sum v (fun i => F a (atom i)))
    (he : ∀ x ∈ (zone Δ r).region, ∀ i : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
      ∀ᶠ a in (stage U : Filter Stage),
        |F a (atom (i a)) / powerKernel Δ 0 (point a.2 (i a)) - c| ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage), |F a (short Δ r a) - c| ≤ M :=
  short_sub_le_at U (Γ := Ring.homogeneous Δ) (F := F) hr hl he

theorem short_le {F : Stage → Dose → ℝ} (hr : 0 < r)
    (hl : ∀ a v, F a v = Cloud.sum v (fun i => F a (atom i)))
    (he : ∀ x ∈ (zone Δ r).region, ∀ i : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
      ∀ᶠ a in (stage U : Filter Stage),
        |F a (atom (i a)) / powerKernel Δ 0 (point a.2 (i a))| ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage), |F a (short Δ r a)| ≤ M :=
  short_le_at U (Γ := Ring.homogeneous Δ) (F := F) hr hl he

theorem double_sub_le {F : Stage → Dose → Dose → ℝ} (hs : 0 < s) (hr : 0 < r)
    (hl : ∀ a u v, F a u v = Cloud.sum u (fun i => Cloud.sum v (fun j => F a (atom i) (atom j))))
    (he : ∀ x ∈ (zone Δ s).region, ∀ y ∈ (zone Δ r).region, ∀ i j : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
      Tendsto (fun a => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y) →
      ∀ᶠ a in (stage U : Filter Stage),
        |F a (atom (i a)) (atom (j a)) / powerKernel Δ 0 (point a.2 (i a)) /
          powerKernel Δ 0 (point a.2 (j a)) - c| ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage), |F a (short Δ s a) (short Δ r a) - c| ≤ M :=
  double_sub_le_at U (Γ := Ring.homogeneous Δ) (F := F) hs hr hl he

theorem double_le {F : Stage → Dose → Dose → ℝ} (hs : 0 < s) (hr : 0 < r)
    (hl : ∀ a u v, F a u v = Cloud.sum u (fun i => Cloud.sum v (fun j => F a (atom i) (atom j))))
    (he : ∀ x ∈ (zone Δ s).region, ∀ y ∈ (zone Δ r).region, ∀ i j : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) →
      Tendsto (fun a => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y) →
      ∀ᶠ a in (stage U : Filter Stage),
        |F a (atom (i a)) (atom (j a)) / powerKernel Δ 0 (point a.2 (i a)) /
          powerKernel Δ 0 (point a.2 (j a))| ≤ M) :
    ∀ᶠ a in (stage U : Filter Stage), |F a (short Δ s a) (short Δ r a)| ≤ M :=
  double_le_at U (Γ := Ring.homogeneous Δ) (F := F) hs hr hl he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
