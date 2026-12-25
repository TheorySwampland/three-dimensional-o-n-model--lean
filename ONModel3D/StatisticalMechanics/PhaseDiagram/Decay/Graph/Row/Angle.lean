module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Parts
public import ONModel3D.StatisticalMechanics.LeeYang.Closed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Reverse

/-! The order of contact in a pair of real polynomials `M`, `N` such that `M + y N` has no
zero when both variables lie in the upper half plane, replica/coefficient.md. At a real
zero of `M` the multiplicity in `N` is at most one lower, with a positive quotient, and
the degree of `N` is at most the degree of `M`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row

open Polynomial Filter
open scoped Topology

variable {M N u w : ℝ[X]} {a : ℝ} {j m n : ℕ}

/-- No common zero in the two upper half planes. -/
def Stable (M N : ℝ[X]) : Prop :=
  ∀ t y : ℂ, 0 < t.im → 0 < y.im → aeval t M + y * aeval t N ≠ 0

theorem root_plus (hj : 1 ≤ j) : ∃ ω : ℂ, 0 < ω.im ∧ ω ^ j = Complex.I := by
  have h0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  refine ⟨Complex.exp ((Real.pi / 2 / j : ℝ) * Complex.I), ?_, ?_⟩
  · rw [Complex.exp_ofReal_mul_I_im]
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ h0]
    nlinarith [Real.pi_pos]
  · rw [← Complex.exp_natCast_mul, ← mul_assoc]
    have h : (j : ℂ) * ((Real.pi / 2 / j : ℝ) : ℂ) = Real.pi / 2 := by
      have : (j : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      push_cast
      field_simp
    rw [h, Complex.exp_pi_div_two_mul_I]

theorem root_minus (hj : 2 ≤ j) : ∃ ω : ℂ, 0 < ω.im ∧ ω ^ j = -Complex.I := by
  have h1 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have h0 : (0 : ℝ) < j := by linarith
  refine ⟨Complex.exp ((3 * (Real.pi / 2) / j : ℝ) * Complex.I), ?_, ?_⟩
  · rw [Complex.exp_ofReal_mul_I_im]
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ h0]
    nlinarith [Real.pi_pos]
  · rw [← Complex.exp_natCast_mul, ← mul_assoc]
    have h : (j : ℂ) * ((3 * (Real.pi / 2) / j : ℝ) : ℂ) * Complex.I =
        (3 : ℕ) * (Real.pi / 2 * Complex.I) := by
      have : (j : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      push_cast
      field_simp
    rw [h, Complex.exp_natCast_mul, Complex.exp_pi_div_two_mul_I, pow_succ, Complex.I_sq]
    ring

/-- A quotient close to a real multiple of a number in the upper half plane. -/
theorem eventually_quotient {z : ℝ → ℂ} {b : ℝ} (hz : Tendsto z (𝓝[>] 0) (𝓝 (b : ℂ)))
    (hw : w.eval b ≠ 0) {c : ℂ} (hc : 0 < (c * (u.eval b / w.eval b : ℝ)).im) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), aeval (z r) w ≠ 0 ∧ 0 < (c * (aeval (z r) u / aeval (z r) w)).im := by
  have hp (p : ℝ[X]) : Tendsto (fun r => aeval (z r) p) (𝓝[>] 0) (𝓝 ((p.eval b : ℝ) : ℂ)) := by
    have h := (p.continuous_aeval (A := ℂ)).tendsto (b : ℂ) |>.comp hz
    rwa [show aeval (b : ℂ) p = ((p.eval b : ℝ) : ℂ) from aeval_algebraMap_apply_eq_algebraMap_eval b p]
      at h
  have hw' : ((w.eval b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  have hq := (Complex.continuous_im.tendsto _).comp
    (((hp u).div (hp w) hw').const_mul c)
  rw [← Complex.ofReal_div] at hq
  exact ((hp w).eventually_ne hw').and (hq.eventually (lt_mem_nhds hc))

theorem tendsto_ray (a : ℝ) (ω : ℂ) :
    Tendsto (fun r : ℝ => (a : ℂ) + r * ω) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
  have hc : Continuous fun r : ℝ => (a : ℂ) + r * ω := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- A direction in the upper half plane excludes the local form of the pair. -/
theorem Stable.exclude (h : Stable M N) (hM : M = (X - C a) ^ (n + j) * u)
    (hN : N = (X - C a) ^ n * w) (hw : w.eval a ≠ 0) {ω : ℂ} (hω : 0 < ω.im)
    (hc : 0 < (-ω ^ j * (u.eval a / w.eval a : ℝ)).im) : False := by
  obtain ⟨r, ⟨h0, h1⟩, hr⟩ := ((eventually_quotient (tendsto_ray a ω) hw hc).and
    self_mem_nhdsWithin).exists
  have hr : 0 < r := hr
  let t : ℂ := a + r * ω
  have ht : 0 < t.im := by simpa [t] using mul_pos hr hω
  refine h t ((r : ℂ) ^ j * (-ω ^ j * (aeval t u / aeval t w))) ht ?_ ?_
  · rw [← Complex.ofReal_pow, Complex.re_ofReal_mul |> fun _ => Complex.im_ofReal_mul]
    exact mul_pos (pow_pos hr j) h1
  · have h0' : aeval t w ≠ 0 := h0
    have hx : aeval t (X - C a) = r * ω := by simp [t]
    rw [hM, hN, map_mul, map_mul, map_pow, map_pow, hx]
    field_simp
    ring

/-- The multiplicity of a zero of `M` in `N`. -/
theorem Stable.local (h : Stable M N) (hM : M ≠ 0) (a : ℝ) :
    ∃ d, 0 ≤ d ∧ QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Local M N a d := by
  open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole in
  by_cases hd : (X - C a) ^ M.rootMultiplicity a ∣ N
  · exact ⟨0, le_rfl, by rw [Local, C_0, zero_mul, sub_zero]; exact hd⟩
  have hN : N ≠ 0 := fun h => hd (h ▸ dvd_zero _)
  obtain ⟨u, hu, hu0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd M hM a
  obtain ⟨w, hw, hw0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd N hN a
  have hu0 : u.eval a ≠ 0 := fun h => hu0 (dvd_iff_isRoot.mpr h)
  have hw0 : w.eval a ≠ 0 := fun h => hw0 (dvd_iff_isRoot.mpr h)
  have hlt : N.rootMultiplicity a < M.rootMultiplicity a := by
    by_contra hle
    exact hd ((pow_dvd_pow _ (not_lt.mp hle)).trans ⟨w, hw⟩)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hlt
  have hM' : M = (X - C a) ^ (N.rootMultiplicity a + (j + 1)) * u := by
    rw [← add_assoc, ← hj]
    exact hu
  have hκ : 0 < u.eval a / w.eval a := by
    by_contra hn
    have hneg := (not_lt.mp hn).lt_of_ne (div_ne_zero hu0 hw0)
    obtain ⟨ω, hω, he⟩ := root_plus (Nat.le_add_left 1 j)
    refine h.exclude hM' hw hw0 hω ?_
    rw [he, Complex.im_mul_ofReal]
    simpa using hneg
  have hj0 : j = 0 := by
    by_contra hne
    obtain ⟨ω, hω, he⟩ := root_minus (show 2 ≤ j + 1 by omega)
    refine h.exclude hM' hw hw0 hω ?_
    rw [he, Complex.im_mul_ofReal]
    simpa using hκ
  subst hj0
  have hb : blade M a = (X - C a) ^ N.rootMultiplicity a * u := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero a)
    rw [mul_blade ((rootMultiplicity_pos hM).mp (by omega))]
    conv_lhs => rw [hM']
    ring
  refine ⟨w.eval a / u.eval a, by rw [← inv_div]; exact (inv_pos.mpr hκ).le, ?_⟩
  have hx : X - C a ∣ w - C (w.eval a / u.eval a) * u := by
    refine dvd_iff_isRoot.mpr ?_
    rw [IsRoot.def, eval_sub, eval_mul, eval_C, div_mul_cancel₀ _ hu0, sub_self]
  rw [Local, hb, show M.rootMultiplicity a = N.rootMultiplicity a + 1 by omega, pow_succ]
  have he : N - C (w.eval a / u.eval a) * ((X - C a) ^ N.rootMultiplicity a * u) =
      (X - C a) ^ N.rootMultiplicity a * (w - C (w.eval a / u.eval a) * u) := by
    linear_combination hw
  rw [he]
  exact mul_dvd_mul_left _ hx

/-- The degree of `N` does not exceed the degree of `M`. -/
theorem Stable.degree (h : Stable M N) (hM : 0 < M.leadingCoeff) (hN : 0 < N.leadingCoeff) :
    N.natDegree ≤ M.natDegree := by
  by_contra hlt
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (not_le.mp hlt)
  obtain ⟨ω, hω, he⟩ := root_plus (Nat.le_add_left 1 j)
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hω
  have hz : Tendsto (fun r : ℝ => ((0 : ℝ) : ℂ) + r * ω⁻¹) (𝓝[>] 0) (𝓝 ((0 : ℝ) : ℂ)) :=
    tendsto_ray 0 ω⁻¹
  have e0 (p : ℝ[X]) : p.reverse.eval 0 = p.leadingCoeff := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
  obtain ⟨r, ⟨h0, h1⟩, hr⟩ := ((eventually_quotient (u := M.reverse) (w := N.reverse) hz
    (by rw [e0]; exact hN.ne') (c := Complex.I) (by
      rw [e0, e0, Complex.im_mul_ofReal]
      simpa using div_pos hM hN)).and self_mem_nhdsWithin).exists
  have hr : 0 < r := hr
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let t : ℂ := (r : ℂ)⁻¹ * ω
  have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero hr') hω0
  have hs : ((0 : ℝ) : ℂ) + r * ω⁻¹ = t⁻¹ := by
    rw [mul_inv, inv_inv, Complex.ofReal_zero, zero_add]
  have hrev (p : ℝ[X]) : aeval t p = t ^ p.natDegree * aeval t⁻¹ p.reverse := by
    let _ : Invertible t := invertibleOfNonzero ht0
    have := eval₂_reverse_mul_pow (algebraMap ℝ ℂ) t p
    rw [invOf_eq_inv] at this
    rw [aeval_def, aeval_def, ← this, mul_comm]
  rw [hs] at h0 h1
  have ht : 0 < t.im := by
    change 0 < ((r : ℂ)⁻¹ * ω).im
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.mpr hr) hω
  refine h t (((r ^ (j + 1) : ℝ) : ℂ) * (Complex.I * (aeval t⁻¹ M.reverse / aeval t⁻¹ N.reverse)))
    ht ?_ ?_
  · rw [Complex.im_ofReal_mul]
    exact mul_pos (pow_pos hr _) h1
  · have htj : t ^ (j + 1) * (r : ℂ) ^ (j + 1) = Complex.I := by
      rw [← mul_pow, show t * r = ω by simp only [t]; field_simp, he]
    rw [hrev M, hrev N, hj, add_assoc, pow_add t, Complex.ofReal_pow]
    have : (t ^ M.natDegree * t ^ (j + 1) * aeval t⁻¹ N.reverse) *
        (Complex.I * (aeval t⁻¹ M.reverse / aeval t⁻¹ N.reverse)) =
        t ^ M.natDegree * t ^ (j + 1) * Complex.I * aeval t⁻¹ M.reverse := by
      linear_combination t ^ M.natDegree * t ^ (j + 1) * Complex.I *
        mul_div_cancel₀ (aeval t⁻¹ M.reverse) h0
    linear_combination (r : ℂ) ^ (j + 1) * this +
      t ^ M.natDegree * Complex.I * aeval t⁻¹ M.reverse * htj +
      t ^ M.natDegree * aeval t⁻¹ M.reverse * Complex.I_sq

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row
end
