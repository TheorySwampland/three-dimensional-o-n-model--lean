module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first and second order controls follow from sampling at the smaller scale.
Only the order of the jet depends on the ratio of the two exponential rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Source.Expansion
open Real Filter Finset
open scoped Topology

variable {K B r t h E : ℝ} {n : ℕ} {f g : ℝ → ℝ}

theorem Jet.sample (hn : 2 ≤ n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {h E K : ℝ} {f : ℝ → ℝ},
      0 < h → h ≤ 1/2 → 0 ≤ E → Jet n K f →
      (∀ t : ℝ, |t| ≤ 1/2 → |f t| ≤ E) →
      Taylor (C*(E+K*h^n)/h^2) f := by
  obtain ⟨A,hA,ha⟩ := samples hn
  refine ⟨100*A,by linarith only [hA],?_⟩
  intro h E K f hh hl hE hj he
  have hK := hj.nonneg
  obtain ⟨p,⟨c,hc,hp⟩,hf⟩ := hj
  have h₀ : f 0 = c 0 := by
    have hv := hf 0 (by norm_num)
    rw [abs_zero,zero_pow (by omega : n ≠ 0),mul_zero] at hv
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp hv)).trans (at_zero hp)
  have hA' := zero_lt_one.trans_le hA
  let B := 3*A*(E+K*h^n)
  have hB : E+K*h^n ≤ B := le_mul_of_one_le_left (by positivity) (by linarith only [hA])
  have hL := (le_add_of_nonneg_right (by positivity : 0 ≤ K*h^n)).trans hB
  have hQ := (le_add_of_nonneg_left hE).trans hB
  have hP := hE.trans hL
  have hu : ∀ i, |c i * h^i| ≤ B := by
    intro i
    by_cases hi : i < n
    · rw [show B = A*(3*(E+K*h^n)) by unfold B; ring]
      refine ha hh (by positivity) ?_ i hi
      intro t ht
      have ht' := ht.trans hl
      have hw := remainder (f := p) one_pos hK (by simpa using hc :
        ∀ j, |c j * (1:ℝ)^j| ≤ K) (hp t (by linarith only [ht'])) ht' n
      rw [div_one,abs_sub_comm] at hw
      have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht n) hK
      have hi := abs_add_le ((∑ j ∈ range n, c j * t^j) - p t) (p t - f t)
      rw [sub_add_sub_cancel,abs_sub_comm (p t) (f t)] at hi
      have hx := abs_add_le ((∑ j ∈ range n, c j * t^j) - f t) (f t)
      rw [sub_add_cancel] at hx
      linarith only [hi,hx,hw,he t ht',hE,hm,hf t ht']
    rw [abs_mul,abs_of_pos (by positivity : 0 < h^i)]
    exact (mul_le_mul (hc _) (pow_le_pow_of_le_one hh.le (by linarith only [hl])
      (not_lt.mp hi)) (by positivity) hK).trans hQ
  have hd : |c 1| *h ≤ B := by simpa only [pow_one,abs_mul,abs_of_pos hh] using hu 1
  have hr (t : ℝ) (ht : |t| ≤ 1/2) :
      |f t-f 0-c 1*t| ≤ 100*A*(E+K*h^n)/h^2*t^2 := by
    let r := |t|/h
    have hp₀ : 0 ≤ r := by unfold r; positivity
    have hd' : |c 1| *|t| ≤ B*r := by
      convert! mul_le_mul_of_nonneg_right hd hp₀ using 1
      unfold r
      field_simp
    rw [show 100*A*(E+K*h^n)/h^2*t^2 = 100/3*B*r^2 by unfold B r; rw [div_pow,sq_abs]; ring]
    rcases le_total (h/2) |t| with hm|hm
    · have h₁ : 1 ≤ 2*r := by unfold r; rw [← mul_div_assoc,le_div_iff₀ hh]; linarith only [hm]
      have h₂ := mul_le_mul_of_nonneg_left h₁ hP
      have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hP hp₀)
      refine (abs_sub ..).trans ?_
      rw [abs_mul]
      linarith only [abs_sub (f t) (f 0),he t ht,he 0 (by norm_num),hL,hd',h₂,h₃,hE,
        mul_nonneg hP (sq_nonneg r)]
    have hr := remainder (f := p) hh hP hu (hp t (by linarith only [ht])) hm 2
    rw [sum_range_succ,sum_range_one,pow_zero,mul_one,pow_one] at hr
    have hy := pow_le_pow_of_le_one hp₀ (by
      unfold r
      rw [div_le_iff₀ hh]
      linarith only [hh,hm] : r ≤ 1) hn
    have hx : K*|t|^n ≤ B*r^2 := by
      convert! mul_le_mul hQ hy (by positivity) hP using 1
      unfold r
      rw [div_pow]
      field_simp
    rw [h₀,sub_sub,← sub_add_sub_cancel (f t) (p t) (c 0+c 1*t)]
    refine (abs_add_le ..).trans ((add_le_add ((hf t ht).trans hx) hr).trans ?_)
    change B*r^2 + 2*B*r^2 ≤ _
    linarith only [mul_nonneg hP (sq_nonneg r)]
  have ht : HasDerivAt f (c 1) 0 := by
    rw [hasDerivAt_iff_tendsto]
    let D := 100*A*(E+K*h^n)/h^2
    have hu : Tendsto (fun t : ℝ => D*|t|) (𝓝 0) (𝓝 0) := by
      have hi : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
      simpa only [abs_zero,mul_zero] using hi.abs.const_mul D
    refine squeeze_zero' (Eventually.of_forall (fun t => by positivity)) ?_ hu
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/2)] with t ht
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
    rw [sub_zero,smul_eq_mul,mul_comm t,Real.norm_eq_abs,Real.norm_eq_abs]
    by_cases h₀ : t = 0
    · simp [h₀]
    refine (mul_le_mul_of_nonneg_left (hr t ht.le) (by positivity : 0 ≤ |t|⁻¹)).trans_eq ?_
    change |t|⁻¹ * (D*t^2) = _
    rw [← sq_abs]
    field_simp
  refine ⟨ht.differentiableAt,?_,?_⟩
  · rw [ht.deriv,le_div_iff₀ (by positivity),sq,← mul_assoc]
    have hx := (mul_le_mul_of_nonneg_right hd hh.le).trans
      (mul_le_of_le_one_right hP (by linarith only [hl]))
    exact hx.trans (by unfold B; linarith only [mul_nonneg hA'.le (show 0 ≤ E+K*h^n by positivity)])
  rw [ht.deriv]
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
