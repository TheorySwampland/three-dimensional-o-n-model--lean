module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Plane
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Small
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Small
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Elementary

/-! Uniform finite-volume estimates from the variance bound on the active window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure

open Filter Set PhaseDiagram Moderate
open Moderate.Pressure (outer mem_outer growth volume planeRatio)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {a b c : Fin N} {k : ℕ} {u s h : ℝ}

theorem frames (hN : 8 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hv : Variance β a b c) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, Frame β a b c k u := by
  obtain ⟨m, hm, hm'⟩ := Moderate.Variance.levelBound hab hβ.le
  obtain ⟨L, hL, hL'⟩ := Moderate.Pressure.exists_small_field (by omega) hβ hz hab hca hcb
  obtain ⟨A, hA, hA'⟩ := Anisotropy.anisotropyBound hβ hab hca hcb
  have he := Moderate.Pressure.elementary hβ.le hab hca hcb
  have hs : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      u ≤ 1 / 2 ∧ u ≤ m ∧ L * u ≤ 1 / 4 ∧ A * u ≤ 1 / 128 := by
    have h : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h1 := h.const_mul L
    have h2 := h.const_mul A
    rw [mul_zero] at h1 h2
    exact (h.eventually_le_const (by norm_num)).and ((h.eventually_le_const hm).and
      ((h1.eventually_le_const (by norm_num)).and (h2.eventually_le_const (by norm_num))))
  filter_upwards [self_mem_nhdsWithin, hs, rise_and_gain N, hv] with u hu hu' hu'' hv'
  change 0 < u at hu
  obtain ⟨hu2, hum, huL, huA⟩ := hu'
  have hu1 := hu2.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
  have hh : u ^ 375 ≤ 1 / 2 :=
    (pow_le_of_le_one hu.le hu1 (by norm_num : (375 : ℕ) ≠ 0)).trans hu2
  filter_upwards [hv', hL' _ (pow_pos hu 375) hh,
    hA' _ _ (pow_pos hu 375) (by positivity : 0 < u ^ 4 / 64)] with k hV hS hT
  have hs1 : u ^ (Q - 4) ≤ 1 := Real.rpow_le_one hu.le hu1 (by norm_num [Q])
  refine ⟨hu, hu1, he, ?_, hS.trans (field_small hu huL), hu''.1, hu''.2, ?_, hV⟩
  · intro s hs
    have h1 : u ^ Q ≤ u := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num [Q] : (1 : ℝ) ≤ Q)
    exact h1.trans (hum.trans (by
      simpa using hm' k s 1 hs.1 (hs.2.trans hs1) zero_lt_one le_rfl))
  · intro s hs h hh hp
    have hz' := (pow_pos hu 375).trans_le hh.1
    exact (hT h hh s ⟨hs.1, hs.2.trans hs1⟩).trans
      (anisotropy_small hu hu1 hum hA.le huA hs hz'.le
        (hm' k s h hs.1 (hs.2.trans hs1) hz' hh.2) hp)

theorem Frame.growth_le (w : Frame β a b c k u) (hN : 8 ≤ N.val)
    (hβ : 0 ≤ β) (hab : a ≠ b) (hc : c ∈ outer a b) :
    growth β a b k (u ^ (Q - 4) * planeRatio N) ≤ volume k * (2 * u ^ Q) := by
  have hu := w.pos
  choose! H hH using (fun s hs => w.root (s := s) hs)
  have h0 : u ^ (Q - 4) ∈ Icc 0 (u ^ (Q - 4)) := ⟨by positivity, le_rfl⟩
  obtain ⟨h1, h2⟩ := hH _ h0
  have h3 := w.along hN hab hc hH h0
  have h4 : excess β a b c k (u ^ (Q - 4)) (H (u ^ (Q - 4))) ≤ u ^ 4 :=
    h3.trans (by linarith [pow_pos hu 4])
  refine (endpoint hN hβ hab hc h0.1 ((pow_pos hu 375).le.trans h1.1)
    (pow_pos hu 4).le h4).trans_eq ?_
  rw [h2, split_power hu, two_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure
end
