module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! A persistent descent in successively finer angle tables contradicts
nondecrease between limiting fixed endpoints of the same visit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

/-- The lower derivative bound is local to the late part of each table.
The threshold may grow arbitrarily fast with the table index. -/
structure Tables (M : ℕ → ℝ → ℝ) (T L e : ℕ → ℝ) : Prop where
  large : Tendsto L atTop atTop
  small : Tendsto (fun k => e k * L k) atTop (𝓝 0)
  slope : ∀ᶠ k in atTop, ∀ u v : ℝ, T k ≤ u → u ≤ v → Window.Slope (M k) u v (e k)

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {K F O : Set X} {m : X → ℝ}
  {M : ℕ → ℝ → ℝ} {T L e : ℕ → ℝ} {a b q : ℝ}

namespace Tables

/-- Choose a fixed band of positive width, and cut each descent after
its last visit to the upper level and before its first subsequent visit
to the lower one. The endpoints of the resulting band belong to the
same table as both quiet windows. -/
theorem no_drop (h : Tables M T L e) (hc : Trajectory Y K) (hw : Quiet Y M T L F m)
    (hO : ∀ P ∈ F, O ∈ 𝓝 P) (hm : Nondecreasing Y F O m)
    (ha : a < q) (hb : q < b)
    (hv : ∀ᶠ k in atTop, (∃ᶠ s in atTop, b < M k s) ∧ ∃ᶠ s in atTop, M k s < a) :
    False := by
  obtain ⟨d, hd, N, hN⟩ := hw.uniform hc hO q
  let δ := min (d / 2) (min ((q - a) / 2) ((b - q) / 2))
  have hδ : 0 < δ :=
    lt_min (half_pos hd) (lt_min (half_pos (sub_pos.mpr ha)) (half_pos (sub_pos.mpr hb)))
  obtain ⟨hδd, hδa, hδb⟩ : δ ≤ d / 2 ∧ δ ≤ (q - a) / 2 ∧ δ ≤ (b - q) / 2 :=
    ⟨min_le_left _ _, le_min_iff.mp (min_le_right _ _)⟩
  obtain ⟨u, v, hu, huv⟩ := Window.late_drop T hv
  have hcut : ∀ᶠ k in atTop, ∃ l r : ℝ, u k ≤ l ∧ l ≤ r ∧
      Window.Slope (M k) l r (e k) ∧ M k l = q + 2 * δ ∧ M k r = q - 2 * δ ∧
      ∀ t ∈ Icc l r, |M k t - q| ≤ 2 * δ := by
    filter_upwards [h.slope, huv] with k hs hk
    obtain ⟨_, hT, ho, hhi, hlo⟩ := hk
    have hs' := hs _ _ hT ho
    obtain ⟨l, r, hl, hlr, hr, hx⟩ := Window.cut (q := q) hs'.cont ho hδ
      (by linarith only [hhi, hδb]) (by linarith only [hlo, hδa])
    exact ⟨l, r, hl, hlr, hs'.mono hl hr, hx⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp hcut
  choose! l r hlr using hn
  have hw' := eventually_atTop.mpr ⟨n, hlr⟩
  obtain ⟨p, t, hpt, hp, ht, _, high, low⟩ :=
    Window.pair (q := q) hδ h.large h.small
      (hw'.mono fun _ hi => hi.2.2.1)
      ((huv.and hw').mono fun _ hi =>
        ⟨hi.1.1.trans hi.2.1, hi.2.2.1, hi.2.2.2.2.1.ge, hi.2.2.2.2.2.1.le⟩)
  have hL := h.large.eventually_ge_atTop 0
  have hleft : Tendsto (fun i => l i + 2 * L i) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hu
    filter_upwards [hw', hL] with i hi hiL
    exact hi.1.trans (le_add_of_nonneg_right (mul_nonneg two_pos.le hiL))
  have hstay : ∀ᶠ i in atTop, T i + 2 * L i ≤ l i + 2 * L i ∧ p i ≤ t i ∧
      ∀ s ∈ Icc (l i + 2 * L i) (r i - 2 * L i), Y s ∈ O := by
    filter_upwards [huv, hw', hpt, hL, eventually_ge_atTop N, hleft.eventually_ge_atTop N]
      with i hi hcut' ho hLi hNi hNl
    have hstart := add_le_add_left (hi.2.1.trans hcut'.1) (2 * L i)
    refine ⟨hstart, ho.le, fun s hs => hN i hNi s (hNl.trans hs.1) (hstart.trans hs.1) ?_⟩
    intro w hw''
    apply le_trans (hcut'.2.2.2.2.2 w ?_) (by linarith only [hδd])
    obtain ⟨hlo, hhi⟩ := abs_le.mp hw''
    exact ⟨by linarith only [hs.1, hlo, hLi], by linarith only [hs.2, hhi, hLi]⟩
  have hle := hw.compare hc hm hleft hstay hp ht high low
  linarith only [hle, hδ]

end Tables

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
