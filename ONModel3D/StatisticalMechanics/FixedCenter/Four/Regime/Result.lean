module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Window
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Likelihood
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Gaussian
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Count
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Tail

/-! A single sufficiently small positive tilt satisfies every local and mesh restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime

open Filter
open scoped Topology

variable {β t : ℝ}

theorem eventually_short (hβ : 0 < β) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Endpoint.cost 1 * b t ≤ 1 / (16 * β) := by
  have h := b_zero.const_mul (Endpoint.cost 1)
  rw [mul_zero] at h
  exact h.eventually_le_const (by positivity)

theorem eventually_small (hβ : 0 < β) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Small β t := by
  have htiny : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1 / 2097152 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by norm_num))
  have hrare := Rare.eventually_le hβ (show Rare.D β ≤ Rare.D β + 1000 by linarith)
  filter_upwards [Word.eventually_small, htiny, (center_top β).eventually_ge_atTop 1,
    b_zero.eventually_le_const zero_lt_one, L_top.eventually_gt_atTop 0,
    eventually_growth β, eventually_floor β, eventually_power β, eventually_window β,
    eventually_hy, eventually_short hβ, b_zero.eventually_le_const (Buffer.threshold_pos hβ),
    eventually_hexp β, eventually_hL β, eventually_count β, eventually_leaf, eventually_tail,
    hrare, Outside.eventually_large (Rare.constant β)] with
    t hw ht hc hu hLam hg hf hp hW hy hs hb he hL hn hl hT hr hlog
  have ht' : t < 1 / 2 := ht.trans_lt (by norm_num)
  have h₀ := b_pos hw.pos
  have h₁ := (Rare.constant_pos hβ).le.trans hlog
  have hη := eta_le hw.pos (ht.trans (by norm_num)) hc h₁
  exact {
    pos := hw.pos
    half := ht'
    center := hc
    time := h₀
    unit := hu
    radius := mul_pos (zero_lt_one.trans_le hc) (Real.sqrt_pos.mpr h₀)
    lambda := hLam
    word := hw
    growth := hg
    floor := hf
    power := hp
    window := hW
    hy := hy
    short := hs
    buffer := hb
    cutoff := cutoff_le β hw.pos ht'.le h₁
    hexp := he
    hL := hL
    hη := hη.trans ht
    eta := hη
    count := hn
    leaf := hl
    tail := hT
    rare := hr
    log := hlog }

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime
end
