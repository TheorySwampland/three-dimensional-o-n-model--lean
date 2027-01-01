module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Threshold.Multiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Above the fixed central cutoff both moving gates are exactly one.
The allowable chord threshold is independent of the lattice visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point radius)
open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open Final.Moment (Test Shape Range Weight Minor Suitable readWeighted)
open scoped Topology

variable {t s u h K A B n ε C b R : ℝ} {x y z q : Point 2}
    {F : Frame} {w : Window}

open Final.Raw (gateAt)

def Narrow (K n R ε : ℝ) :=
  8*ε*(exp 1*exp n)^2 ≤ K⁻¹*(R⁻¹/4)^2 ∧ 2*ε*exp n ≤ 1

theorem narrow (hK : 1 ≤ K) (hr : 0 < R) (n : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ Narrow K n R ε := by
  have hk := zero_lt_one.trans_le hK
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ := (ht.const_mul 8).mul_const ((exp 1*exp n)^2)
  have h₂ := (ht.const_mul 2).mul_const (exp n)
  rw [mul_zero,zero_mul] at h₁ h₂
  filter_upwards [self_mem_nhdsWithin,
    h₁.eventually_le_const (by positivity : 0 < K⁻¹*(R⁻¹/4)^2),
    h₂.eventually_le_const zero_lt_one] with ε hε ha hb
  exact ⟨hε,ha,hb⟩

theorem outside (e : Bench K t s u x) (hr : 0 < R)
    (he : Narrow K n R ε) (hb : b ∈ Ioc 0 ε)
    (hx : Lattice.outer t s n x u ≠ 0) (hy : cut (R⁻¹/4) y ≠ 1) :
    movingGate s b (lengthLog t s x u) y = 1 := by
  have ha := hb.1
  have hc := exp_le_exp.mpr e.time.2
  have hh := mul_le_mul_of_nonneg_right hc (exp_pos n).le
  have h₁ := (mul_le_mul (mul_le_mul_of_nonneg_left hb.2 (by norm_num : (0:ℝ) ≤ 8))
    (pow_le_pow_left₀ (by positivity) hh 2) (sq_nonneg _)
    (mul_nonneg (by norm_num) (ha.le.trans hb.2))).trans
      (he.1.trans (mul_le_mul_of_nonneg_right e.curve.1 (sq_nonneg _)))
  have h₂ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.2 zero_le_two)
    (exp_pos n).le).trans he.2
  have h := Lattice.moving_one (M := -log b) e.curvature e.motion hx
    (show 0 < R⁻¹/4 by positivity) hy
  rw [neg_neg,exp_log ha] at h
  exact h h₁ h₂

theorem difference (e : Bench K t s u x) (hr : 0 < R)
    (he : Narrow K n R ε) (hb : b ∈ Ioc 0 ε)
    (hx : Lattice.outer t s n x u ≠ 0) (F : Frame) (z : Site) :
    gateAt F t s u b x z - gateAt F t s u ε x z =
      restrict F R (gateAt F t s u b x) z - restrict F R (gateAt F t s u ε x) z := by
  unfold restrict gateAt
  by_cases hy : cut (R⁻¹/4) (F.position z) = 1
  · rw [hy,one_mul,one_mul]
  rw [outside e hr he hb hx hy,outside e hr he ⟨hb.1.trans_le hb.2,le_rfl⟩ hx hy,sub_self,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold
end
