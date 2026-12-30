module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conversion of a uniform axial estimate to any prescribed additive
power. The cutoff is chosen before the dilation step and the constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter
open scoped Topology
namespace Decorrelation

variable {B C d c J q θ a b z : ℝ} {n k : ℕ}

/-- The two ends are damped by the same distance m. The rest of the
annulus is used only for decay off the vacuum. -/
def Bound (C q θ a b z : ℝ) (n : ℕ) : Prop :=
  ∀ m : ℕ, m+m ≤ n → z - a*b ≤ C * θ^(n-(m+m)) * ((a+q^m)*(b+q^m))

theorem estimate (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    {u e : ℝ} (hu : u ≤ 1/3) (he : 0 ≤ e) (he' : e ≤ 1)
    (hz : z - a*b ≤ u * ((a+e)*(b+e))) : z ≤ 2*a*b + e := by
  have hm := hz.trans (mul_le_mul_of_nonneg_right hu
    (mul_nonneg (add_nonneg ha.1 he) (add_nonneg hb.1 he)))
  have h₁ := mul_le_of_le_one_left he ha.2
  have h₂ := mul_le_of_le_one_left he hb.2
  have h₃ := mul_le_of_le_one_left he he'
  linarith only [hm,h₁,h₂,h₃,mul_nonneg ha.1 hb.1]

theorem steps (B : ℝ) (hc : 0 < c) (N : ℕ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, d^c * B^(N+3) < 1 := by
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := hid.rpow_const_nhds_zero hc
  exact (hl.mul_const _).eventually_lt_const (by rw [zero_mul]; exact one_pos)

theorem remainder (hB : 1 < B) (hq : 0 ≤ q) (hQ : q ≤ (B^(4*k))⁻¹)
    (hd : 0 < d) (hd' : d ≤ 1) (hk : J ≤ c*k) (hn : 1 ≤ d^c * B^(n+3))
    {m : ℕ} (hm : n+3 ≤ 4*m) : q^m ≤ d^J := by
  have hB₀ := zero_lt_one.trans hB
  have hp : (B^(4*m))⁻¹ ≤ d^c := (inv_le_iff_one_le_mul₀ (by positivity)).mpr
    (hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB.le hm) (by positivity)))
  refine (pow_le_pow_left₀ hq hQ m).trans ?_
  rw [inv_pow,← pow_mul,show 4*k*m = 4*m*k by ring,pow_mul,← inv_pow]
  refine (pow_le_pow_left₀ (by positivity) hp k).trans ?_
  rw [← Real.rpow_mul_natCast hd.le]
  exact Real.rpow_le_rpow_of_exponent_ge hd hd' hk

theorem relative (hB : 1 < B) (hq : 0 ≤ q) (hQ : q ≤ (B^(4*k))⁻¹)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (C : ℝ) (hc : 0 < c) (hJ : 0 < J) (hk : J ≤ c*k) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ n : ℕ, 1 ≤ d^c * B^(n+3) →
      ∀ a b z : ℝ, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 →
        Bound C q θ a b z n → z ≤ 2*a*b + d^J := by
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ').const_mul C
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually_le_const
    (show C * 0 < 1/3 by rw [mul_zero]; norm_num))
  filter_upwards [self_mem_nhdsWithin,steps B hc (3*N+18),
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with d hd hu hd'
  change 0 < d at hd
  intro n hn a b z ha hb hz
  have hbig : 3*N+18 < n := by
    by_contra! he
    exact hu.not_ge (hn.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hB.le (Nat.add_le_add_right he 3)) (by positivity)))

  have he := remainder hB hq hQ hd hd'.le hk hn (m := n/3) (by omega)
  refine (estimate ha hb (hN (n-(n/3+n/3)) (by omega)) (pow_nonneg hq _)
      (he.trans (Real.rpow_le_one hd.le hd'.le hJ.le)) (hz (n/3) (by omega))).trans ?_
  exact add_le_add le_rfl he

end Decorrelation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
