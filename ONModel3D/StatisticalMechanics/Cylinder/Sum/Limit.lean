module

public import ONModel3D.StatisticalMechanics.Cylinder.Sum.Bound
import Mathlib.Tactic

/-! The cut is made in time frequencies only. A single finite set
suffices for every spatial label and every uniformly bounded weight,
including the two coefficients of a real Fourier reading. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sum

open Filter Shape
open Excess (lower)
open scoped Topology

variable {N : ℕ+} {β ρ m δ a : ℝ} {M : ℕ} [NeZero M]

theorem pointwise_power (hp : Shape.Power N β ρ m M δ a) (hd : 0 < δ) (ha : 0 < a)
    (i : Fin N) (k : Momentum) (j : ℤ) :
    Tendsto (fun L => spectral N L β ρ m M δ i k j) widths
      (𝓝 (if i = 0 then 0 else 1 / wave M (j,k))) := by
  by_cases hz : (j,k) = (0 : Frequency)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    simpa [spectral_zero,wave] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ+ => (0:ℝ)) widths (𝓝 0))
  obtain ⟨C,_,hC⟩ := hp
  have ht : Tendsto (fun L => Shape.target M (lower δ L) i (j,k)) widths
      (𝓝 (if i = 0 then 0 else 1 / wave M (j,k))) := by
    by_cases hi : i = 0
    · simp only [Shape.target,ite_eq_left hi]
      exact tendsto_const_nhds
    have h := (Excess.lower_small hd).const_add (wave M (j,k))
    rw [add_zero] at h
    simp only [Shape.target,ite_eq_right hi,propagator]
    exact tendsto_const_nhds.div h (wave_pos (NeZero.pos _) hz).ne'
  have he : Tendsto (fun L => spectral N L β ρ m M δ i k j -
      Shape.target M (lower δ L) i (j,k)) widths (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (((tendsto_rpow_atTop ha).comp Skew.width_limit).const_div_atTop C)
    filter_upwards [hC,eventually_fundamental M (j,k)] with L hL hf
    rw [Real.norm_eq_abs,spectral_apply hf hz]
    exact (hL _ (lower_mem hd L) i _ hf).1
  simpa only [sub_add_cancel,zero_add] using he.add ht

private theorem weight_bound {a x C y : ℝ} (hC : 0 ≤ C) (ha : |a| ≤ C) (hx : |x| ≤ y) :
    ‖a*x‖ ≤ C*y := by
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul ha hx (abs_nonneg _) hC

theorem weighted_power (hp : Shape.Power N β ρ m M δ a) (hd : 0 < δ) (hu : δ < a/16)
    (i : Fin N) (k : Momentum) (A : ℤ → ℝ) {C : ℝ} (hA : ∀ j, |A j| ≤ C) :
    Tendsto (fun L => ∑' j : ℤ, A j * spectral N L β ρ m M δ i k j) widths
      (𝓝 (if i = 0 then 0 else ∑' j : ℤ, A j / wave M (j,k))) := by
  obtain ⟨g,hg,h⟩ := dominated_power hp hd hu
  have hC := (abs_nonneg _).trans (hA 0)
  have ht := tendsto_tsum_of_dominated_convergence (hg.mul_left C)
    (fun j => (pointwise_power hp hd (by linarith) i k j).const_mul (A j))
    (h.mono fun _ hL j => weight_bound hC (hA j) (hL i k j))
  by_cases hi : i = 0
  · simpa only [ite_eq_left hi,mul_zero,tsum_zero] using ht
  simpa only [ite_eq_right hi,mul_one_div] using ht

private theorem remainder_le {f g : ℤ → ℝ} (hg : Summable g) (h : ∀ j, ‖f j‖ ≤ g j)
    (B : Finset ℤ) :
    |(∑' j, f j) - ∑ j ∈ B, f j| ≤ (∑' j, g j) - ∑ j ∈ B, g j := by
  have hf := Summable.of_norm_bounded hg h
  rw [← hf.sum_add_tsum_compl (s := B), ← hg.sum_add_tsum_compl (s := B),
    add_sub_cancel_left,add_sub_cancel_left, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (hf.norm.subtype _)).trans
    ((hf.norm.subtype _).tsum_le_tsum (fun j => h j) (hg.subtype _))

theorem tail_power (hp : Shape.Power N β ρ m M δ a) (hd : 0 < δ) (hu : δ < a/16)
    (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ B : Finset ℤ in atTop, ∀ᶠ L in widths, ∀ i k (A : ℤ → ℝ), (∀ j, |A j| ≤ C) →
      |(∑' j, A j * spectral N L β ρ m M δ i k j) -
        ∑ j ∈ B, A j * spectral N L β ρ m M δ i k j| < ε := by
  obtain ⟨g,hg,h⟩ := dominated_power hp hd hu
  have ht : Tendsto (fun B : Finset ℤ => ∑ j ∈ B, C * g j) atTop (𝓝 (∑' j, C * g j)) :=
    (hg.mul_left C).hasSum
  have he := (tendsto_const_nhds (x := ∑' j, C * g j)).sub ht
  rw [sub_self] at he
  filter_upwards [he.eventually_lt_const hε] with B hB
  filter_upwards [h] with L hL i k A hA
  exact (remainder_le (hg.mul_left C) (fun j => weight_bound hC (hA j) (hL i k j)) B).trans_lt hB

theorem pointwise (hp : Peaks N β ρ m M δ) (hd : 0 < δ)
    (i : Fin N) (k : Momentum) (j : ℤ) :
    Tendsto (fun L => spectral N L β ρ m M δ i k j) widths
      (𝓝 (if i = 0 then 0 else 1 / wave M (j,k))) :=
  pointwise_power (power_half.mpr hp) hd (by norm_num) i k j

theorem weighted (hp : Peaks N β ρ m M δ) (hd : 0 < δ) (hu : δ < 1/32)
    (i : Fin N) (k : Momentum) (A : ℤ → ℝ) {C : ℝ} (hA : ∀ j, |A j| ≤ C) :
    Tendsto (fun L => ∑' j : ℤ, A j * spectral N L β ρ m M δ i k j) widths
      (𝓝 (if i = 0 then 0 else ∑' j : ℤ, A j / wave M (j,k))) :=
  weighted_power (power_half.mpr hp) hd (by linarith) i k A hA

theorem tail (hp : Peaks N β ρ m M δ) (hd : 0 < δ) (hu : δ < 1/32)
    (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ B : Finset ℤ in atTop, ∀ᶠ L in widths, ∀ i k (A : ℤ → ℝ), (∀ j, |A j| ≤ C) →
      |(∑' j, A j * spectral N L β ρ m M δ i k j) -
        ∑ j ∈ B, A j * spectral N L β ρ m M δ i k j| < ε :=
  tail_power (power_half.mpr hp) hd (by linarith) C hC ε hε

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sum
