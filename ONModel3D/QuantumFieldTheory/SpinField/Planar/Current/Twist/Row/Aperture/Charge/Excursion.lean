module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Excursion.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Flat

/-! Normalize the two ordered marks at their different scales.
Flatness supplies the final small factor after summing the pointwise
excursion cost over both sites and the entire endpoint window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open Filter NonGaussian Qualification
open Threshold (axial)
open Scaling.Record.Axis (volumeWeight)
open Scaling.Record.Contact (Annulus region window clock Flat)
open Chosen (Law)
open scoped ENNReal

variable {ν : Law} {V : Annulus} {C H : ℝ} {j k : ℕ} {u : ℕ → ℕ}

private theorem normalize_marks (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H)
    (hC : 0 < C) (hk : k ≤ j) (hw : volumeWeight ν j ≤ H * volumeWeight ν (j-k))
    {ε : ℝ} (hs : pairFactor V * C * Real.sqrt H ≤ (2:ℝ)^k * ε) :
    pairFactor V * C * ((2:ℝ)^j)^3 * ((2:ℝ)^(j-k))^3 * amplitude ν (2^j)^2 ≤
      ε * clock ν j * clock ν (j-k) := by
  have hF := pairFactor_pos V
  have ha := amplitude_pos hν (2^j)
  have hd := Cover.amplitude_drop hν hH hk hw
  have hm : pairFactor V * C * amplitude ν (2^j) ≤ ε * amplitude ν (2^(j-k)) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^k)
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (amplitude_pos hν _).le
  have hu := mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ ((2:ℝ)^j)^3 * ((2:ℝ)^(j-k))^3 * amplitude ν (2^j))
  unfold clock
  convert hu using 1 <;> ring

theorem small_of_point (hν : IsFreeBoundaryState betaChi ν) (V : Annulus)
    (hH : 0 < H) (hf : Flat ν u H) (hu : Tendsto u atTop atTop) (l : ℕ) (h : ℝ)
    (hp : ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ j ≥ m, ∀ᶠ N in atTop,
      ∀ x ∈ region V j, ∀ y ∈ region V j, ∀ e ∈ window j, ∀ t : ℝ, t ≤ 2^(j-m) →
        (∑' v, ∑' w, ∑' r, entry V N j t (h*2^(j-l)) x y e v w r) ≤
          ENNReal.ofReal (C * axial ν (2^j) * amplitude ν (2^j)^2))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      mass ν V N (u n) (2*2^(u n-k)) (h*2^(u n-l)) ≤
        ENNReal.ofReal (ε * clock ν (u n) * clock ν (u n-k)) := by
  obtain ⟨m,D,hD,hp'⟩ := hp
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [eventually_gt_atTop m,ht.eventually_ge_atTop
    (pairFactor V * D * Real.sqrt H / ε)] with k hk hs
  filter_upwards [hu.eventually (eventually_ge_atTop k),hf k] with n hn hw
  have hr : 2 * (2:ℝ)^(u n-k) ≤ 2^(u n-m) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ one_le_two (by omega)
  filter_upwards [hp' (u n) (by omega)] with N hN
  exact (sum_point hν hD (fun x hx y hy e he' => hN x hx y hy e he' _ hr)).trans
    (ENNReal.ofReal_le_ofReal (normalize_marks hν hH hD hn hw ((div_le_iff₀ he).mp hs)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
