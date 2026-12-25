module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Balanced

/-! The bound of the masses in a positive field, plateau/tilted.md (2) with (5): the
fourth balanced moment in the source of the amplitude `a` against the transverse
two-point function and the responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open MeasureTheory
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value labels)
open scoped ComplexConjugate

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j k : Fin N}
  {f : I → ℝ} {S : Finset I} {a t : ℝ}

/-- The coefficient of the balanced moment is bounded by the values on the unit interval. -/
def IsCoefficient (C : ℝ) : Prop := ∀ (p : Polynomial ℂ) (Q : ℝ),
  p.natDegree ≤ 8 → (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖p.eval (x : ℂ)‖ ≤ Q) → ‖p.coeff 4‖ ≤ C * Q

variable [Nonempty I] (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hJ : ∀ e, 0 ≤ J e)

include hij hJ

theorem field_reach (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) (z : I) :
    load u v J i j (field S f t) (field S f t) [dot z] [] ≤
      t / √2 * reach (gibbs (exchange u v J)) i j S f z *
        load u v J i j (field S f t) (field S f t) [] [] := by
  have hp := field_nonneg (S := S) hf ht
  have h := load_row (u := u) (v := v) hij hJ hp hp (dot_nonneg z)
  rwa [show load u v J i j 0 (field S f t) [dot z] [] = t / √2 * reach (gibbs (exchange u v J))
    i j S f z by rw [field, load_scale hij, reach_eq hij]] at h

theorem field_pair (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) (z z' : I) :
    load u v J i j (field S f t) (field S f t) [dot z, dot z'] [] ≤
      (t / √2 * reach (gibbs (exchange u v J)) i j S f z) *
        (t / √2 * reach (gibbs (exchange u v J)) i j S f z') *
        load u v J i j (field S f t) (field S f t) [] [] := by
  have hp := field_nonneg (S := S) hf ht
  have hL := one_pos.trans_le (one_le_load (u := u) (v := v) hij hJ hp hp)
  have h := load_rayleigh (u := u) (v := v) (P := []) (M := []) hij hJ (field S f t) (field S f t)
    (dot_nonneg z) (dot_nonneg z') (by simp) (by simp)
  have h1 := field_reach (u := u) (v := v) (S := S) hij hJ hf ht z
  have h2 := field_reach (u := u) (v := v) (S := S) hij hJ hf ht z'
  have h0 (z : I) : 0 ≤ load u v J i j (field S f t) (field S f t) [dot z] [] :=
    load_nonneg hij hJ hp hp (by simpa using dot_nonneg z) (by simp)
  refine le_of_mul_le_mul_right (h.trans ((mul_le_mul h2 h1 (h0 z) ((h0 z').trans h2)).trans_eq ?_)) hL
  ring

include hik hjk

theorem mix_first (hf : ∀ x, 0 ≤ f x) (ha : 0 < a) (ht : 0 < t) {θ : ℂ}
    (hc : t * Complex.cos θ = a) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y : I) :
    ‖wheel u v J i k S f t θ (mix i j α x y) /
      (load u v J i j (field S f t) (field S f t) [] [] : ℂ)‖ ≤
        a / √2 * (reach (gibbs (exchange u v J)) i j S f x + reach (gibbs (exchange u v J)) i j S f y) := by
  have hp := field_nonneg (S := S) hf ht.le
  have hL := one_pos.trans_le (one_le_load (u := u) (v := v) hij hJ hp hp)
  have h1 := field_reach (u := u) (v := v) (S := S) hij hJ hf ht.le x
  have h2 := field_reach (u := u) (v := v) (S := S) hij hJ hf ht.le y
  set L := load u v J i j (field S f t) (field S f t) [] []
  have h0 (z : I) : 0 ≤ load u v J i j (field S f t) (field S f t) [dot z] [] :=
    load_nonneg hij hJ hp hp (by simpa using dot_nonneg z) (by simp)
  have hcn : ‖Complex.cos θ‖ = a / t := by
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [show Complex.cos θ = ((a / t : ℝ) : ℂ) by
      push_cast; rw [eq_div_iff ht', mul_comm]; exact hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [mix, wheel_add, wheel_smul, field_one hij hik hjk, field_one hij hik hjk]
  have he : (α : ℂ) * (Complex.cos θ * (load u v J i j (field S f t) (field S f t) [dot x] [] : ℂ)) +
      Complex.cos θ * (load u v J i j (field S f t) (field S f t) [dot y] [] : ℂ) =
      Complex.cos θ * ((α * load u v J i j (field S f t) (field S f t) [dot x] [] +
        load u v J i j (field S f t) (field S f t) [dot y] [] : ℝ) : ℂ) := by push_cast; ring
  rw [he, norm_div, norm_mul, hcn, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hL.le,
    Real.norm_of_nonneg (add_nonneg (mul_nonneg hα (h0 x)) (h0 y)), div_le_iff₀ hL]
  have h3 := mul_le_of_le_one_left (h0 x) hα1
  calc _ ≤ a / t * (t / √2 * reach (gibbs (exchange u v J)) i j S f x * L +
        t / √2 * reach (gibbs (exchange u v J)) i j S f y * L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp

theorem mix_second (hf : ∀ x, 0 ≤ f x) (ha : 0 < a) (ht : 0 < t) {θ : ℂ}
    (hc : t * Complex.cos θ = a) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y : I) :
    ‖wheel u v J i k S f t θ (mix i j α x y ^ 2) /
      (load u v J i j (field S f t) (field S f t) [] [] : ℂ)‖ ≤
        a ^ 2 / 2 * (reach (gibbs (exchange u v J)) i j S f x +
          reach (gibbs (exchange u v J)) i j S f y) ^ 2 +
            2 * lateral (gibbs (exchange u v J)) i j S f t x y := by
  have hp := field_nonneg (S := S) hf ht.le
  have hL := one_pos.trans_le (one_le_load (u := u) (v := v) hij hJ hp hp)
  have hK := lateral_nonneg (u := u) (v := v) (S := S) hij hik hjk hJ hf ht.le x y
  have hb (z z' : I) := field_pair (u := u) (v := v) (S := S) hij hJ hf ht.le z z'
  have hKe := lateral_eq (u := u) (v := v) (J := J) i j S f t x y
  set L := load u v J i j (field S f t) (field S f t) [] []
  set K := lateral (gibbs (exchange u v J)) i j S f t x y
  have h0 (z z' : I) : 0 ≤ load u v J i j (field S f t) (field S f t) [dot z, dot z'] [] :=
    load_nonneg hij hJ hp hp (by simpa using ⟨dot_nonneg z, dot_nonneg z'⟩) (by simp)
  have hd : load u v J i j (field S f t) (field S f t) [dot x] [dot y] -
      load u v J i j (field S f t) (field S f t) [dot x, dot y] [] = K * L := by
    rw [hKe, div_mul_cancel₀ _ hL.ne']
  have hcs : Complex.cos θ ^ 2 = (((a / t) ^ 2 : ℝ) : ℂ) := by
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast
    rw [show Complex.cos θ = a / t by rw [eq_div_iff ht', mul_comm]; exact hc]
  have he : wheel u v J i k S f t θ (mix i j α x y ^ 2) =
      (((a / t) ^ 2 * (α ^ 2 * load u v J i j (field S f t) (field S f t) [dot x, dot x] [] +
        2 * α * load u v J i j (field S f t) (field S f t) [dot x, dot y] [] +
        load u v J i j (field S f t) (field S f t) [dot y, dot y] []) + 2 * α * (K * L) : ℝ) : ℂ) := by
    rw [mix_square, wheel_add, wheel_add, wheel_smul, wheel_smul, field_two hij hik hjk,
      field_two hij hik hjk, field_two hij hik hjk, hcs, ← hd]
    push_cast
    linear_combination ((α : ℂ) ^ 2 / 2 * (load u v J i j (field S f t) (field S f t) [dot x] [dot x] -
        load u v J i j (field S f t) (field S f t) [dot x, dot x] []) - α *
      (load u v J i j (field S f t) (field S f t) [dot x] [dot y] -
        load u v J i j (field S f t) (field S f t) [dot x, dot y] []) + 1 / 2 *
      (load u v J i j (field S f t) (field S f t) [dot y] [dot y] -
        load u v J i j (field S f t) (field S f t) [dot y, dot y] [])) * Complex.I_sq
  have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hα hα1
  have hn : 0 ≤ (a / t) ^ 2 * (α ^ 2 * load u v J i j (field S f t) (field S f t) [dot x, dot x] [] +
        2 * α * load u v J i j (field S f t) (field S f t) [dot x, dot y] [] +
        load u v J i j (field S f t) (field S f t) [dot y, dot y] []) + 2 * α * (K * L) := by
    have := h0 x x; have := h0 x y; have := h0 y y
    positivity
  rw [he, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hL.le,
    Real.norm_of_nonneg hn, div_le_iff₀ hL]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set X := reach (gibbs (exchange u v J)) i j S f x
  set Y := reach (gibbs (exchange u v J)) i j S f y
  have e1 := mul_le_of_le_one_left (h0 x x) hα2
  have e2 := mul_le_of_le_one_left (h0 x y) hα1
  have e3 := mul_le_of_le_one_left (mul_nonneg hK hL.le) hα1
  calc _ ≤ (a / t) ^ 2 * ((t / √2 * X) * (t / √2 * X) * L + 2 * ((t / √2 * X) * (t / √2 * Y) * L) +
        (t / √2 * Y) * (t / √2 * Y) * L) + 2 * (K * L) :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (e1.trans (hb x x))
            ((mul_assoc 2 α _).trans_le (mul_le_mul_of_nonneg_left (e2.trans (hb x y)) zero_le_two)))
              (hb y y)) (sq_nonneg _))
            ((mul_assoc 2 α _).trans_le (mul_le_mul_of_nonneg_left e3 zero_le_two))
    _ = (a ^ 2 / √2 ^ 2 * (X + Y) ^ 2 + 2 * K) * L := by field_simp; ring
    _ = _ := by rw [h2]

theorem core_field {C : ℝ} (hC : IsCoefficient C) (hf : ∀ x, 0 ≤ f x) (ha : 0 < a)
    (ht : 0 < t) (x y : I) : core (gibbs (exchange u v J)) i j k S f 4 a t x y ≤
      C * 645120 * (lateral (gibbs (exchange u v J)) i j S f t x y + a ^ 2 *
        (reach (gibbs (exchange u v J)) i j S f x + reach (gibbs (exchange u v J)) i j S f y) ^ 2) ^ 4 := by
  obtain ⟨θ, hc, hs⟩ := exists_angle ht ha.le
  have hp := field_nonneg (S := S) hf ht.le
  have hL := one_pos.trans_le (one_le_load (u := u) (v := v) hij hJ hp hp)
  have hK := lateral_nonneg (u := u) (v := v) (S := S) hij hik hjk hJ hf ht.le x y
  have h1 : wheel u v J i k S f t θ 1 = (load u v J i j (field S f t) (field S f t) [] [] : ℂ) := by
    rw [moment_zero hik, wheel_load (u := u) (v := v) (J := J) i j k S f t [] [] (F := 1)
      fun σ => by simp [labels]]
    exact Complex.ext rfl (by simpa using wheel_im i k S f t (F := 1) fun σ => by simp)
  have hL0 : (load u v J i j (field S f t) (field S f t) [] [] : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hL.ne'
  have hm1 (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :=
    mix_first (u := u) (v := v) (S := S) hij hik hjk hJ hf ha ht hc h0 h1 x y
  have hm2 (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :=
    mix_second (u := u) (v := v) (S := S) hij hik hjk hJ hf ha ht hc h0 h1 x y
  rw [core_wheel hc hs]
  set L := load u v J i j (field S f t) (field S f t) [] []
  set K := lateral (gibbs (exchange u v J)) i j S f t x y
  set W := reach (gibbs (exchange u v J)) i j S f x + reach (gibbs (exchange u v J)) i j S f y with hW
  have hW0 : 0 ≤ W := add_nonneg (reach_nonneg hij hJ hf x) (reach_nonneg hij hJ hf y)
  set T := K + a ^ 2 * W ^ 2 with hT
  have hT0 : 0 ≤ T := by positivity
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv (α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
      ‖wheel u v J i k S f t θ (mix i j α x y ^ 8) / (L : ℂ)‖ ≤ 645120 * T ^ 4 := by
    have h := wheel_power (u := u) (v := v) (S := S) hij hik hJ hf ha hc hs (by rwa [h1]) hα x y 8
    rw [h1] at h
    refine h.trans ?_
    have hb : 3 * ‖wheel u v J i k S f t θ (mix i j α x y) / (L : ℂ)‖ ^ 2 +
        ‖wheel u v J i k S f t θ (mix i j α x y ^ 2) / (L : ℂ)‖ ≤ 2 * T := by
      have b1 := pow_le_pow_left₀ (norm_nonneg _) (hm1 α hα hα1) 2
      have b2 := hm2 α hα hα1
      rw [mul_pow, div_pow, h2] at b1
      rw [hT]
      linarith
    calc _ ≤ (Nat.factorial 8 : ℝ) * √(2 * T) ^ 8 := by gcongr
      _ = (Nat.factorial 8 : ℝ) * (√(2 * T) ^ 2) ^ 4 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]; norm_num [Nat.factorial]; ring
  let p : Polynomial ℂ := ∑ m ∈ Finset.range 9, Polynomial.C ((Nat.choose 8 m : ℂ) *
    wheel u v J i k S f t θ (lin i j Complex.I x ^ m * lin i j (-Complex.I) y ^ (8 - m))) *
      Polynomial.X ^ m
  have hdeg : (Polynomial.C (L : ℂ)⁻¹ * p).natDegree ≤ 8 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_sum_le_of_forall_le _ _
      fun m hm => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_)
    have := Finset.mem_range.mp hm
    omega
  have h := hC (Polynomial.C (L : ℂ)⁻¹ * p) (645120 * T ^ 4) hdeg fun α h0 h1' => by
    rw [Polynomial.eval_C_mul, ← mix_power, mul_comm, ← div_eq_mul_inv]
    exact hv α h0 h1'
  have hcoef : (Polynomial.C (L : ℂ)⁻¹ * p).coeff 4 = 70 * (wheel u v J i k S f t θ
      (lin i j Complex.I x ^ 4 * lin i j (-Complex.I) y ^ 4) / (L : ℂ)) := by
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_single 4]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      norm_num [Nat.choose]
      ring
    · intro m _ hm
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hm.symm]
    · simp
  rw [hcoef, norm_mul, Complex.norm_ofNat] at h
  rw [← Complex.div_ofReal_re]
  have hr := Complex.re_le_norm (wheel u v J i k S f t θ
    (lin i j Complex.I x ^ 4 * lin i j (-Complex.I) y ^ 4) / (L : ℂ))
  have hn := norm_nonneg (wheel u v J i k S f t θ
    (lin i j Complex.I x ^ 4 * lin i j (-Complex.I) y ^ 4) / (L : ℂ))
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
