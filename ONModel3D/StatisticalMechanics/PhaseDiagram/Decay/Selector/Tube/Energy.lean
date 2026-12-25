module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Trial
import Mathlib.Tactic

/-! The capacity of a thin tube, plateau/tube.md, (6). For the tube of width `δ` and length
`√δ` around a point there is a function of the class of the capacity bound whose energy is at
most `√δ / log (1 / δ)` times the square of the Newton kernel, up to a factor which tends to
one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

namespace Trial

/-- The logarithms of the radii in units of `λ = log (1 / δ)`. -/
theorem tendsto_level (c : ℝ) :
    Tendsto (fun s : ℝ => (s / 2 - Real.log s - c) / s) atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun s : ℝ => Real.log s / s) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun s : ℝ => c / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h3 := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h1).sub h2
  simp only [sub_zero] at h3
  refine h3.congr' ((eventually_gt_atTop 0).mono fun s hs => ?_)
  field_simp

theorem tendsto_length : Tendsto (fun δ : ℝ => Real.log (1 / δ)) (𝓝[>] 0) atTop := by
  have h1 := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  exact h1.congr fun δ => by simp

/-- The factor of the energy. -/
def factor (κ D d s l : ℝ) : ℝ := (1 + 4 * κ) * ((1 + κ) ^ 3 * ((1 - 5 * l / d)⁻¹) ^ 2 *
  ((s / 2 - Real.log s - Real.log 2) / s / (2 * ((s / 2 - Real.log s - Real.log 3) / s) ^ 2)) +
    (1 + κ⁻¹) * (4 * (1 - 5 * l / d)⁻¹ / κ + 4 * D / d ^ 2) ^ 2 / Real.pi / s)

theorem tendsto_factor (κ D : ℝ) (d : ℝ) :
    Tendsto (fun δ : ℝ => factor κ D d (Real.log (1 / δ)) √δ) (𝓝[>] 0)
      (𝓝 ((1 + 4 * κ) * (1 + κ) ^ 3)) := by
  have hs := tendsto_length
  have hl : Tendsto (fun δ : ℝ => √δ) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.sqrt_zero] at this
  have hh : Tendsto (fun δ : ℝ => (1 - 5 * √δ / d)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub ((hl.const_mul 5).div_const d)
    simp only [mul_zero, zero_div, sub_zero] at h1
    simpa using h1.inv₀ one_ne_zero
  have h2 := (tendsto_level (Real.log 2)).comp hs
  have h3 := (tendsto_level (Real.log 3)).comp hs
  have h4 := h2.div ((h3.pow 2).const_mul 2) (by norm_num)
  have h5 := ((hh.pow 2).const_mul ((1 + κ) ^ 3)).mul h4
  have h6 := ((((hh.const_mul 4).div_const κ).add_const (4 * D / d ^ 2)).pow 2).const_mul (1 + κ⁻¹)
  have h7 := (h6.div_const Real.pi).div_atTop hs
  have h8 := (h5.add h7).const_mul (1 + 4 * κ)
  refine (h8.congr fun δ => rfl).trans (le_of_eq (congrArg 𝓝 ?_))
  norm_num

/-- The energy bound in the units of the tube. -/
theorem energy_factor {κ D d δ N : ℝ} (hκ : 0 < κ) (hd : 0 < d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hs : 1 ≤ Real.log (1 / δ)) (hdl : 10 * √δ ≤ d) (hN : d ≤ N) (hD : N ≤ D)
    (hΛ : 0 < Real.log (1 / δ) / 2 - Real.log (Real.log (1 / δ)) - Real.log 3) :
    let s := Real.log (1 / δ)
    let l := √δ
    let r := l / s
    let η := κ * l
    Real.log r - Real.log (3 * δ) = s / 2 - Real.log s - Real.log 3 ∧
    (4 * Real.pi)⁻¹ * (((1 + κ) * ((N - 5 * l)⁻¹ * ((1 + κ) / (Real.log r - Real.log (3 * δ)))) ^ 2 *
        (2 * Real.pi * Real.log (r / (2 * δ))) +
          (1 + κ⁻¹) * (4 * (N - 5 * l)⁻¹ / η + 4 / d ^ 2) ^ 2 * (2 * r) ^ 2) * (l + 4 * η)) ≤
      factor κ D d s l * (l / s) * N⁻¹ ^ 2 := by
  intro s l r η
  have hs0 : 0 < s := by linarith
  have hl : 0 < l := Real.sqrt_pos.mpr hδ
  have hl1 : l ≤ 1 := Real.sqrt_le_one.mpr hδ1
  have hN0 : 0 < N := hd.trans_le hN
  have hll : Real.log l = -(s / 2) := by
    simp only [l, s, one_div, Real.log_inv, Real.log_sqrt hδ.le]
    ring
  have hlδ : Real.log δ = -s := by simp only [s, one_div, Real.log_inv, neg_neg]
  have e1 : Real.log r - Real.log (3 * δ) = s / 2 - Real.log s - Real.log 3 := by
    simp only [r]
    rw [Real.log_div hl.ne' hs0.ne', Real.log_mul (by norm_num) hδ.ne', hll, hlδ]
    ring
  have e2 : Real.log (r / (2 * δ)) = s / 2 - Real.log s - Real.log 2 := by
    simp only [r]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div hl.ne' hs0.ne',
      Real.log_mul (by norm_num) hδ.ne', hll, hlδ]
    ring
  refine ⟨e1, ?_⟩
  rw [e1, e2]
  set Λ := s / 2 - Real.log s - Real.log 3 with hΛd
  set Λ' := s / 2 - Real.log s - Real.log 2 with hΛd'
  have hΛ' : 0 < Λ' := by
    have h1 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : 0 < Λ := hΛ
    linarith
  have hΛ0 : 0 < Λ := hΛ
  have hu : 0 < 1 - 5 * l / d := by
    rw [sub_pos, div_lt_one hd]
    linarith
  obtain ⟨h, hhd⟩ : ∃ h, (1 - 5 * l / d)⁻¹ = h := ⟨_, rfl⟩
  have hh : 0 < h := hhd ▸ inv_pos.mpr hu
  set g := (N - 5 * l)⁻¹
  have hg0 : 0 < g := inv_pos.mpr (by linarith)
  have hg : g ≤ N⁻¹ * h := by
    rw [← hhd, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have h1 : 5 * l ≤ N * (5 * l / d) := by
      rw [mul_div_assoc', le_div_iff₀ hd]
      nlinarith
    linarith
  have t1 : g ^ 2 ≤ N⁻¹ ^ 2 * h ^ 2 := (pow_le_pow_left₀ hg0.le hg 2).trans_eq (mul_pow _ _ _)
  have t2 : r * (4 * g / η + 4 / d ^ 2) ≤ s⁻¹ * (N⁻¹ * (4 * h / κ + 4 * D / d ^ 2)) := by
    have h1 : r * (4 * g / η + 4 / d ^ 2) = s⁻¹ * (4 * g / κ + l * (4 / d ^ 2)) := by
      simp only [r, η]
      field_simp
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : 4 * g / κ ≤ N⁻¹ * (4 * h / κ) := by
      calc 4 * g / κ ≤ 4 * (N⁻¹ * h) / κ := by gcongr
        _ = _ := by ring
    have h3 : l * (4 / d ^ 2) ≤ N⁻¹ * (4 * D / d ^ 2) := by
      have h4 : l ≤ N⁻¹ * D := by
        rw [inv_mul_eq_div, le_div_iff₀ hN0]
        nlinarith
      calc l * (4 / d ^ 2) ≤ N⁻¹ * D * (4 / d ^ 2) := by gcongr
        _ = _ := by ring
    linarith
  have t3 : (r * (4 * g / η + 4 / d ^ 2)) ^ 2 ≤ (s⁻¹ * (N⁻¹ * (4 * h / κ + 4 * D / d ^ 2))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) t2 2
  have e3 : (4 * Real.pi)⁻¹ * (((1 + κ) * (g * ((1 + κ) / Λ)) ^ 2 * (2 * Real.pi * Λ') +
      (1 + κ⁻¹) * (4 * g / η + 4 / d ^ 2) ^ 2 * (2 * r) ^ 2) * (l + 4 * η)) =
        l * (1 + 4 * κ) * ((1 + κ) ^ 3 * (Λ' / (2 * Λ ^ 2)) * g ^ 2 +
          (1 + κ⁻¹) / Real.pi * (r * (4 * g / η + 4 / d ^ 2)) ^ 2) := by
    have hpi := Real.pi_pos
    simp only [η]
    field_simp
    ring
  have e4 : factor κ D d s l * (l / s) * N⁻¹ ^ 2 =
      l * (1 + 4 * κ) * ((1 + κ) ^ 3 * (Λ' / (2 * Λ ^ 2)) * (N⁻¹ ^ 2 * h ^ 2) +
        (1 + κ⁻¹) / Real.pi * (s⁻¹ * (N⁻¹ * (4 * h / κ + 4 * D / d ^ 2))) ^ 2) := by
    rw [factor]
    simp only [← hΛd, ← hΛd', hhd]
    field_simp
  rw [e3, e4]
  have hpi := Real.pi_pos
  gcongr

end Trial

open Trial

/-- The lower corner of the tube. -/
def low (z : Space) (δ : ℝ) : Fin 3 → ℝ := ![z 0 - δ / 2, z 1 - δ / 2, z 2 - √δ / 2]

/-- The upper corner of the tube. -/
def high (z : Space) (δ : ℝ) : Fin 3 → ℝ := ![z 0 + δ / 2, z 1 + δ / 2, z 2 + √δ / 2]

/-- The trial function of a thin tube. -/
theorem tube_energy (D d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z y : Space,
    ‖y - z‖ ≤ D → d ≤ ‖y - z‖ → ∃ (ψ : Space → ℝ) (O : Set Space), IsOpen O ∧
      {x : Space | ∀ k, low z δ k ≤ x k ∧ x k ≤ high z δ k} ⊆ O ∧ ContDiff ℝ 2 ψ ∧
        HasCompactSupport ψ ∧ y ∉ closure O ∧ (∀ x ∈ O, ψ x = ‖x - y‖⁻¹) ∧
          (4 * Real.pi)⁻¹ * (∫ x, ‖fderiv ℝ ψ x‖ ^ 2) ≤
            (1 + ε) * (√δ / Real.log (1 / δ)) * ‖y - z‖⁻¹ ^ 2 := by
  let κ := min 1 (ε / 40)
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκε : κ ≤ ε / 40 := min_le_right _ _
  have hκ2 : (1 + 4 * κ) * (1 + κ) ^ 3 < 1 + ε := by
    have h1 : κ ^ 2 ≤ κ := by nlinarith
    have h2 : κ ^ 3 ≤ κ := by nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr h1)]
    have h3 : κ ^ 4 ≤ κ := by nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr h2)]
    nlinarith
  obtain ⟨S, hS⟩ := exists_isStep hκ
  have hl : Tendsto (fun δ : ℝ => √δ) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.sqrt_zero] at this
  have hΛ := ((tendsto_level (Real.log 3)).comp tendsto_length).eventually
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))
  filter_upwards [(tendsto_factor κ D d).eventually (gt_mem_nhds hκ2), hΛ,
    tendsto_length.eventually_ge_atTop 1, hl.eventually (gt_mem_nhds (by positivity : 0 < d / 10)),
    self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (one_pos : (0:ℝ) < 1))]
    with δ h1 h2 h3 h4 h5 h6 z y hD hdy
  have hδ : 0 < δ := h5
  have hlp : 0 < √δ := Real.sqrt_pos.mpr hδ
  have hs0 : 0 < Real.log (1 / δ) := by linarith
  have h7 : 0 < Real.log (1 / δ) / 2 - Real.log (Real.log (1 / δ)) - Real.log 3 := by
    have h8 : 0 < (Real.log (1 / δ) / 2 - Real.log (Real.log (1 / δ)) - Real.log 3) /
        Real.log (1 / δ) := h2
    exact (div_pos_iff_of_pos_right hs0).mp h8
  have hdl : 10 * √δ ≤ d := by linarith
  obtain ⟨e1, e2⟩ := energy_factor hκ hd hδ h6.le h3 hdl hdy hD h7
  have hr : 3 * δ < √δ / Real.log (1 / δ) := by
    have h8 : 0 < Real.log (√δ / Real.log (1 / δ)) - Real.log (3 * δ) := by rw [e1]; exact h7
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp (sub_pos.mp h8)
  have hrl : √δ / Real.log (1 / δ) ≤ √δ := div_le_self hlp.le h3
  have hηl : κ * √δ ≤ √δ := mul_le_of_le_one_left hlp.le hκ1
  obtain ⟨O, hO, hB, hψ, hc, hy, he⟩ :=
    trial_admissible hS hδ hlp hr hrl (by positivity : 0 < κ * √δ) hηl hdl hdy
  refine ⟨_, O, hO, fun x hx => hB ?_, hψ, hc, hy, he, ?_⟩
  · have b0 := hx 0
    have b1 := hx 1
    have b2 := hx 2
    simp only [low, high, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at b0 b1 b2
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith
  · have h8 := energy_le hS hκ hκ1 hδ hlp hr hrl (by positivity : 0 < κ * √δ) hηl hdl hdy
    refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans (e2.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1.le (by positivity)) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube
end
