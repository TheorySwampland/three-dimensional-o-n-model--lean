module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Triangle.System
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.MeanInequalities

/-! The pairing with a nested truncation between the exponents two and four, by the three
lines theorem, slow/triangle.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix

variable {ι κ m n : Type} [Fintype ι] [Fintype κ] [Fintype m] [Fintype n] {p q : ℝ}

/-- The complex power of a nonnegative number, zero at zero. -/
def cpower (a : ℝ) (w : ℂ) : ℂ := if a = 0 then 0 else Complex.exp (w * Real.log a)

theorem norm_cpower {a : ℝ} (ha : 0 ≤ a) {w : ℂ} (hw : w.re ≠ 0) : ‖cpower a w‖ = a ^ w.re := by
  rcases ha.eq_or_lt with rfl | h
  · simp [cpower, Real.zero_rpow hw]
  · rw [cpower, ite_eq_right h.ne', Complex.norm_exp, Complex.re_mul_ofReal, Real.rpow_def_of_pos h,
      mul_comm]

theorem cpower_one {a : ℝ} (ha : 0 ≤ a) : cpower a 1 = a := by
  rcases ha.eq_or_lt with rfl | h
  · simp [cpower]
  · rw [cpower, ite_eq_right h.ne', one_mul, ← Complex.ofReal_exp, Real.exp_log h]

theorem differentiable_cpower (a : ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun z => cpower a (f z) := by
  unfold cpower
  split_ifs
  · exact differentiable_const _
  · exact (hf.mul_const _).cexp

variable {u : ι → m → ℝ} {v : ι → n → ℝ} {x : κ → m → ℝ} {y : κ → n → ℝ} {r : m → n → Prop}

/-- The pairing of the truncation of one combination with another one. -/
def crossing (r : m → n → Prop) (u : ι → m → ℝ) (v : ι → n → ℝ) (x : κ → m → ℝ)
    (y : κ → n → ℝ) (c : ι → ℂ) (d : κ → ℂ) : ℂ :=
  ∑ j, d j * pairing (x j) (y j) (crop r (assemble c u v))

theorem differentiable_crossing {c : ℂ → ι → ℂ} {d : ℂ → κ → ℂ}
    (hc : ∀ i, Differentiable ℂ fun z => c z i) (hd : ∀ j, Differentiable ℂ fun z => d z j) :
    Differentiable ℂ fun z => crossing r u v x y (c z) (d z) := by
  have h (a : m) (b : n) : Differentiable ℂ fun z => crop r (assemble (c z) u v) a b := by
    by_cases g : r a b
    · simp only [crop, of_apply, ite_eq_left g, assemble]
      exact Differentiable.fun_sum fun i _ => (hc i).mul_const _
    · simp only [crop, of_apply, ite_eq_right g]
      exact differentiable_const _
  refine Differentiable.fun_sum fun j _ => (hd j).mul ?_
  exact Differentiable.fun_sum fun a _ => (Differentiable.fun_sum fun b _ =>
    (h a b).const_mul _).const_mul _

/-- The square bound. -/
theorem crossing_sq_le (hu : Bessel u) (hv : Bessel v) (hx : Bessel x) (hy : Bessel y)
    (c : ι → ℂ) (d : κ → ℂ) :
    ‖crossing r u v x y c d‖ ^ 2 ≤ (∑ j, ‖d j‖ ^ 2) * ∑ i, ‖c i‖ ^ 2 :=
  (norm_sum_mul_sq_le' _ _).trans (mul_le_mul_of_nonneg_left
    ((sum_pairing_sq_le hx hy _).trans ((frob_crop_le _ _).trans (frob_assemble_le hu hv c)))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The fourth order bound. -/
theorem crossing_le (hr : Nested r) (hu : Bessel u) (hv : Bessel v) (hx : Bessel x)
    (hy : Bessel y) (c : ι → ℂ) (d : κ → ℂ) :
    ‖crossing r u v x y c d‖ ≤
      (∑ j, ‖d j‖ ^ (4/3 : ℝ)) ^ (3/4 : ℝ) * (√2 * (∑ i, ‖c i‖ ^ 4) ^ (1/4 : ℝ)) := by
  set N := crop r (assemble c u v)
  have h1 : ∑ j, ‖pairing (x j) (y j) N‖ ^ 4 ≤ 4 * ∑ i, ‖c i‖ ^ 4 :=
    (sum_pairing_four_le hx hy N).trans ((frob_crop_mul_le hr _).trans
      (mul_le_mul_of_nonneg_left (frob_assemble_mul_le hu hv c) (by norm_num)))
  have h2 : (4 : ℝ) ^ (1/4 : ℝ) = √2 := by
    rw [Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : Real.HolderConjugate (4/3) 4 := by
    rw [Real.holderConjugate_iff]; norm_num
  have h4 := Real.inner_le_Lp_mul_Lq Finset.univ (fun j => ‖d j‖)
    (fun j => ‖pairing (x j) (y j) N‖) h3
  simp only [abs_norm] at h4
  calc _ ≤ ∑ j, ‖d j‖ * ‖pairing (x j) (y j) N‖ :=
        (_root_.norm_sum_le _ _).trans_eq (by simp only [norm_mul]; rfl)
    _ ≤ _ := h4
    _ ≤ _ := by
      rw [← h2, ← Real.mul_rpow (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)]
      rw [show 1/(4/3 : ℝ) = 3/4 by norm_num]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
        (by positivity)
      refine le_trans (le_of_eq ?_) h1
      exact Finset.sum_congr rfl fun j _ => by exact_mod_cast Real.rpow_natCast _ 4

/-- The interpolated bound of the pairing. -/
theorem crossing_interpolate (hp : 2 ≤ p) (hp' : p ≤ 4) (h : p.HolderConjugate q)
    (hr : Nested r) (hu : Bessel u) (hv : Bessel v) (hx : Bessel x) (hy : Bessel y)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    ‖crossing r u v x y (fun i => (a i : ℂ)) fun j => (b j : ℂ)‖ ≤
      √2 * (∑ i, a i ^ p) ^ (1/p) * (∑ j, b j ^ q) ^ (1/q) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := h.symm.pos
  have hpq : 1/p + 1/q = 1 := by simpa using h.inv_add_inv_eq_one
  set A := ∑ i, a i ^ p with hA
  set B := ∑ j, b j ^ q with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hb j) _
  let α : ℂ → ℂ := fun z => p * (1/2 - z/4)
  let β : ℂ → ℂ := fun z => q * (1/2 + z/4)
  have hα (z : ℂ) : (α z).re = p * (1/2 - z.re/4) := by simp [α]
  have hβ (z : ℂ) : (β z).re = q * (1/2 + z.re/4) := by simp [β]
  let F : ℂ → ℂ := fun z =>
    crossing r u v x y (fun i => cpower (a i) (α z)) fun j => cpower (b j) (β z)
  have hF : Differentiable ℂ F := differentiable_crossing
    (fun i => differentiable_cpower _ (by fun_prop)) fun j => differentiable_cpower _ (by fun_prop)
  have na (z : ℂ) (hz : z.re ≤ 1) (i : ι) : ‖cpower (a i) (α z)‖ = a i ^ (p * (1/2 - z.re/4)) := by
    rw [norm_cpower (ha i), hα]
    rw [hα]; exact (mul_pos hp0 (by linarith)).ne'
  have nb (z : ℂ) (hz : 0 ≤ z.re) (j : κ) :
      ‖cpower (b j) (β z)‖ = b j ^ (q * (1/2 + z.re/4)) := by
    rw [norm_cpower (hb j), hβ]
    rw [hβ]; exact (mul_pos hq0 (by linarith)).ne'
  have grow {t s w : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hw : s ≤ w) : t ^ s ≤ (1 + t) ^ w :=
    (Real.rpow_le_rpow ht (by linarith) hs).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hw)
  have bound : BddAbove ((Norm.norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨√((∑ j, ((1 + b j) ^ q) ^ 2) * ∑ i, ((1 + a i) ^ p) ^ 2), ?_⟩
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    refine Real.le_sqrt_of_sq_le ((crossing_sq_le hu hv hx hy _ _).trans ?_)
    refine mul_le_mul (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · rw [nb z hz]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (hb j) _) (grow (hb j)
        (mul_nonneg hq0.le (by linarith)) (mul_le_of_le_one_right hq0.le (by linarith))) 2
    · rw [na z hz']
      exact pow_le_pow_left₀ (Real.rpow_nonneg (ha i) _) (grow (ha i)
        (mul_nonneg hp0.le (by linarith)) (mul_le_of_le_one_right hp0.le (by linarith))) 2
  have line0 (z : ℂ) (hz : z.re = 0) : ‖F z‖ ≤ (A * B) ^ (1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    refine Real.le_sqrt_of_sq_le ((crossing_sq_le hu hv hx hy _ _).trans_eq ?_)
    rw [mul_comm, hA, hB]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [na z (by linarith), hz, ← Real.rpow_natCast, ← Real.rpow_mul (ha i)]
      congr 1; push_cast; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [nb z hz.ge, hz, ← Real.rpow_natCast, ← Real.rpow_mul (hb j)]
      congr 1; push_cast; ring
  have line1 (z : ℂ) (hz : z.re = 1) : ‖F z‖ ≤ B ^ (3/4 : ℝ) * (√2 * A ^ (1/4 : ℝ)) := by
    have eB : ∑ j, ‖cpower (b j) (β z)‖ ^ (4/3 : ℝ) = B := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [nb z (by linarith), hz, ← Real.rpow_mul (hb j)]
      congr 1; ring
    have eA : ∑ i, ‖cpower (a i) (α z)‖ ^ 4 = A := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [na z hz.le, hz, ← Real.rpow_natCast, ← Real.rpow_mul (ha i)]
      congr 1; push_cast; ring
    have h := crossing_le hr hu hv hx hy (fun i => cpower (a i) (α z)) fun j => cpower (b j) (β z)
    rwa [eA, eB] at h
  set θ : ℝ := 2 - 4/p with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ, sub_nonneg, div_le_iff₀ hp0]; linarith
  have hθ1 : θ ≤ 1 := by
    have : 1 ≤ 4/p := by rw [le_div_iff₀ hp0]; linarith
    linarith
  have eA : 1/2 - θ/4 = 1/p := by rw [hθ]; field_simp; ring
  have eB : 1/2 + θ/4 = 1/q := by linarith
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F
    (z := (θ : ℂ)) (a := (A * B) ^ (1/2 : ℝ)) (b := B ^ (3/4 : ℝ) * (√2 * A ^ (1/4 : ℝ)))
    ⟨hθ0, hθ1⟩ hF.diffContOnCl bound line0 line1
  have e1 : α θ = 1 := by
    have : p * (1/2 - θ/4) = 1 := by rw [eA]; field_simp
    simpa [α] using congrArg (fun t : ℝ => (t : ℂ)) this
  have e2 : β θ = 1 := by
    have : q * (1/2 + θ/4) = 1 := by rw [eB]; field_simp
    simpa [β] using congrArg (fun t : ℝ => (t : ℂ)) this
  have e3 : F θ = crossing r u v x y (fun i => (a i : ℂ)) fun j => (b j : ℂ) := by
    simp only [F, e1, e2, cpower_one (ha _), cpower_one (hb _)]
  rw [e3, Complex.ofReal_re] at key
  refine key.trans ?_
  have s0 : 0 ≤ √2 := Real.sqrt_nonneg _
  have rA := Real.rpow_nonneg hA0 (1/4)
  rw [Real.mul_rpow hA0 hB0, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow s0 rA,
    ← Real.rpow_mul hA0, ← Real.rpow_mul hB0, ← Real.rpow_mul hA0, ← Real.rpow_mul hB0]
  have pA : A ^ (1/2 * (1 - θ)) * A ^ (1/4 * θ) = A ^ (1/p) := by
    have e : 1/2 * (1 - θ) + 1/4 * θ = 1/p := by rw [← eA]; ring
    rw [← Real.rpow_add' hA0 (by rw [e]; positivity), e]
  have pB : B ^ (1/2 * (1 - θ)) * B ^ (3/4 * θ) = B ^ (1/q) := by
    have e : 1/2 * (1 - θ) + 3/4 * θ = 1/q := by rw [← eB]; ring
    rw [← Real.rpow_add' hB0 (by rw [e]; positivity), e]
  have pS : √2 ^ θ ≤ √2 := by
    conv_rhs => rw [← Real.rpow_one √2]
    exact Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.mpr (by norm_num)) hθ1
  calc _ = √2 ^ θ * (A ^ (1/2 * (1 - θ)) * A ^ (1/4 * θ)) *
        (B ^ (1/2 * (1 - θ)) * B ^ (3/4 * θ)) := by ring
    _ ≤ _ := by
      rw [pA, pB]
      gcongr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
