module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angular.Definition

/-! # From the selected charts to the Fourier data -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

open QFTInfra.Foundation
open Real (exp)
open Grid (Law)
open Shear (Gap Good Regular gamma rotate slide)
open Harmonic (row seamCost period BoundedCharts Family coeff)

namespace Angular

variable {V : Signal} {L : ℕ → ℝ → ℝ} {ν : Law}
    {N C R b η H : ℝ} {d : ℕ} {t j : Fin 3}

theorem cutoff_pos (hr : 0 < R) : 0 < cutoff R :=
  Real.rpow_pos_of_pos hr _

theorem cutoff_le (hN : 2000 ≤ N) (hr : exp (N^200) ≤ R) :
    cutoff R ≤ exp (-(N^6)) / 2 := by
  have h : 1 ≤ N := by linarith only [hN]
  have hR := (Real.exp_pos _).trans_le hr
  have hl := (Real.le_log_iff_exp_le hR).mpr hr
  rw [cutoff, Real.rpow_def_of_pos hR, le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by linarith only [Real.add_one_le_exp 1])
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hl, Harmonic.decay_order hN (by decide : 6 < 200),
    one_le_pow₀ (n := 6) h]

theorem weight_lower (hN : 2000 ≤ N) (hd : (d : ℝ) ≤ N) :
    exp (-(64*N^7)) ≤ weight d (exp (-(N^6)) / 2) := by
  have h : 1 ≤ N := by linarith only [hN]
  have he : exp (-(2*N^6)) ≤ exp (-(N^6)) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    refine (mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by linarith only [Real.add_one_le_exp 1])
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [one_le_pow₀ (n := 6) h]
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le he (32*d))
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ N^6 by positivity)]

theorem Atlas.readings (ha : Atlas ν V R N C) (hN : 2000 ≤ N)
    (hc : 0 ≤ C) (hh : 16 * (C+126) ≤ N) (hr : exp (N^200) ≤ R) :
    Harmonic.Readings ν R N (spectrum V N C) := by
  intro d hd hd' t j ht l x hx hg
  have hu : exp (-(N^6)) / 2 ≤ 1 :=
    (half_le_self (Real.exp_pos _).le).trans (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))
  obtain ⟨F, hf, he, _⟩ := ha d hd hd' t j ht l x _ (cutoff_le hN hr) hu hx hg
  exact ⟨_, ⟨hd, F, hf, rfl⟩, hf.charts.readings hN hc hh (weight_lower hN hd') he⟩

theorem Record.bound {F : ℂ → ℂ} (hf : Record V N C d F)
    (hN : 2000 ≤ N) (hb : b ∈ Icc 0 (N^16)) (hl : 0 ≤ H) (hc : Cost V N d b H)
    {a : ℝ} (ha : |a| = b) (u : ℝ) : ‖row F a u‖ ≤ exp (H+1) := by
  obtain ⟨t, j, l, x, s, η, hs, ht, he⟩ := hf.reads a (ha.trans_le hb.2) u
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add he (hc t j l x s η
    (hs.trans ha) ht)).trans ?_)
  rw [Real.exp_add]
  linarith only [Harmonic.eps_le_one hN, Real.one_le_exp_iff.mpr hl,
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos H).le]

theorem modes (hN : 2000 ≤ N) (hb : b ∈ Icc 0 (N^16)) (hl : 0 ≤ H)
    (hc : Cost V N d b H) {a : ℤ → ℂ} (ha : a ∈ spectrum V N C d) :
    Harmonic.CoeffBound N b (H + 40*N^2) a := by
  obtain ⟨_, F, hf, rfl⟩ := ha
  have he := hf.charts.modes hN hb (add_nonneg hl zero_le_one)
    (fun _ hs u => hf.bound hN hb hl hc hs u)
  intro k hk
  refine (he k hk).trans (Real.exp_le_exp.mpr ?_)
  linarith only [one_le_pow₀ (n := 2) (show 1 ≤ N by linarith only [hN])]

end Angular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
