module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Source

/-! The source of the amplitude `a` is a causal imaginary source together with a real
field on the third axis, so the powers of a nonnegative combination of two null
coordinates are controlled by the first two moments, plateau/tilted.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open MeasureTheory
open StatisticalMechanics.LeeYang (partition Admits Axis signal signal_add signal_smul signal_beam
  causal projection phase)
open LayerBridge.Capacity (exchange continuous_exchange admit_field Allowed)
open Product (value ray ray_causal signal_plus signal_minus)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (scale_causal causal_add)
open scoped ComplexConjugate

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j k : Fin N}
  {f : I → ℝ} {S : Finset I} {a t : ℝ}

theorem slope_split (ha : 0 < a) (t : ℝ) :
    ∃ b c : ℝ, 0 ≤ c ∧ c ≤ a ∧ slope a t = b + Complex.I * c := by
  by_cases h : a ≤ t
  · exact ⟨√(t ^ 2 - a ^ 2), 0, le_rfl, ha.le, by simp [slope, h]⟩
  · refine ⟨0, √(a ^ 2 - t ^ 2), Real.sqrt_nonneg _, ?_, by simp [slope, h]⟩
    exact Real.sqrt_le_iff.mpr ⟨ha.le, by nlinarith [sq_nonneg t]⟩

theorem part_cut (c : Fin N) (S : Finset I) (f : I → ℝ) (σ : I → Spin N) :
    (∑ x, (cut S f x : ℂ) * ((σ x).val c : ℂ)) = (part c S f σ : ℂ) := by
  classical
  rw [part, Complex.ofReal_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S),
    Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ S)) fun y hy => by
      simp [cut, (Finset.mem_filter.mp hy).2], add_zero, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  exact Finset.sum_congr rfl fun y hy => by simp [cut, hy]

/-- The nonnegative combination of the two null coordinates. -/
def mix (i j : Fin N) (α : ℝ) (x y : I) : C(I → Spin N, ℂ) :=
  (α : ℂ) • lin i j Complex.I x + lin i j (-Complex.I) y

omit [Fintype I] in
theorem mix_apply (i j : Fin N) (α : ℝ) (x y : I) (σ : I → Spin N) :
    mix i j α x y σ = α * coord i j (σ x) + conj (coord i j (σ y)) := by
  simp [mix, lin, comp, coord]

variable (hij : i ≠ j) (hik : i ≠ k) (hJ : ∀ e, 0 ≤ J e)

include hij hik hJ

theorem wheel_power (hf : ∀ x, 0 ≤ f x) (ha : 0 < a) {θ : ℂ}
    (hc : t * Complex.cos θ = a) (hs : t * Complex.sin θ = slope a t)
    (h0 : wheel u v J i k S f t θ 1 ≠ 0) {α : ℝ} (hα : 0 ≤ α) (x y : I) (n : ℕ) :
    ‖wheel u v J i k S f t θ (mix i j α x y ^ n) / wheel u v J i k S f t θ 1‖ ≤ n.factorial *
      √(3 * ‖wheel u v J i k S f t θ (mix i j α x y) / wheel u v J i k S f t θ 1‖ ^ 2 +
        ‖wheel u v J i k S f t θ (mix i j α x y ^ 2) / wheel u v J i k S f t θ 1‖) ^ n := by
  obtain ⟨b, c, hc0, hca, hsl⟩ := slope_split ha t
  let g := cut S f
  let H' : (I → Spin N) → ℝ := LayerBridge.Capacity.field u v J k g 0 (√2 * b) 0 (fun _ => 0)
  have hA : Admits i H' := admit_field u v hJ hik g 0 (√2 * b) 0
    ⟨0, 0, 0, by simp, by simp, fun σ => by simp [LeeYang.linearField]⟩
  let V : Axis I N → ℝ := (√2 * a) • ray i k (c / a) g
  let W : Axis I N → ℝ := ray i j 1 (α • dot x) + ray i j (-1) (dot y)
  have hV : V ∈ causal I i := scale_causal (ray_causal hik (cut_nonneg hf) (by
    rw [abs_of_nonneg (by positivity)]; exact (div_le_one ha).mpr hca)) (by positivity)
  have hW : W ∈ causal I i := causal_add
    (ray_causal hij (smul_nonneg hα (dot_nonneg x)) (by simp)) (ray_causal hij (dot_nonneg y) (by simp))
  have hZ := LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := J) N)
  have hZ' := LeeYang.partition_pos hA.1
  have hw (σ : I → Spin N) : Complex.exp (Complex.I * signal i V σ) * (Real.exp (H' σ) : ℂ) =
      Complex.exp (turned i k S f t θ σ) * (Real.exp (exchange u v J σ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hp : (projection g k σ : ℂ) = part k S f σ := by
      rw [← part_cut, projection]; push_cast; rfl
    have hH : (H' σ : ℂ) = exchange u v J σ + √2 * b * part k S f σ := by
      simp only [H', LayerBridge.Capacity.field, Complex.ofReal_add, Complex.ofReal_mul, hp,
        Complex.ofReal_zero]
      ring
    rw [hH, signal_smul, ray, signal_add, signal_smul, signal_beam, signal_beam, part_cut, part_cut,
      phase, phase, ite_eq_left rfl, ite_eq_right hik.symm, turned]
    simp only [axisPart, ContinuousMap.coe_mk]
    have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    push_cast
    rw [hsl] at hs
    field_simp
    linear_combination (-(√2 : ℂ) * a * part i S f σ) * Complex.I_sq -
      (√2 : ℂ) * part i S f σ * hc - (√2 : ℂ) * part k S f σ * hs
  have hm (σ : I → Spin N) : signal i W σ = -Complex.I * mix i j α x y σ := by
    rw [signal_add, signal_plus hij, signal_minus hij, value_smul, ← coord_eq, ← coord_eq, mix_apply]
    ring
  let κ : ℂ := partition (exchange (N := N) u v J) / partition H'
  have hκ : κ ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hZ.ne') (Complex.ofReal_ne_zero.mpr hZ'.ne')
  have hT (n : ℕ) : taylor H' i V W n =
      κ * ((-Complex.I) ^ n * wheel u v J i k S f t θ (mix i j α x y ^ n)) := by
    rw [taylor, wheel, ← cmean_const_mul, cmean, cmean, div_mul_div_comm, mul_comm (partition _ : ℂ),
      mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hZ.ne')]
    congr 1
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [mul_assoc, hw, hm, mul_pow, ContinuousMap.pow_apply]
    ring
  have hT0 : cmean H' (fun σ => Complex.exp (Complex.I * signal i V σ)) ≠ 0 := by
    have h := hT 0
    simp only [taylor, pow_zero, one_mul] at h
    rw [h]
    exact mul_ne_zero hκ h0
  have hq (n : ℕ) : ‖taylor H' i V W n / taylor H' i V W 0‖ =
      ‖wheel u v J i k S f t θ (mix i j α x y ^ n) / wheel u v J i k S f t θ 1‖ := by
    rw [hT, hT, mul_div_mul_left _ _ hκ, pow_zero, pow_zero, one_mul, mul_div_assoc, norm_mul,
      norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  have h := taylor_le hA hV hW hT0 n
  rw [hq, hq, pow_one, mul_comm (n.factorial : ℂ), ← div_div, norm_div, hq, Complex.norm_natCast,
    div_le_iff₀ (by positivity)] at h
  rw [mul_comm]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
