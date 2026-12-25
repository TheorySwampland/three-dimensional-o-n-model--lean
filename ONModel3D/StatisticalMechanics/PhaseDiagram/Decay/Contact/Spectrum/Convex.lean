module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.ConvexLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Scale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Law
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Source
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Mul

/-! Convexity of the ratio of two consecutive insertions of positive labels in the
strength of the positive source, plateau/score.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open Filter MeasureTheory Set
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value labels ray rays ray_causal rays_causal signal_plus signal_minus tags_rays
  admits_exchange)
open StatisticalMechanics.LeeYang (signal signal_add Axis)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (tags)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (causal_add)
open scoped ComplexConjugate Topology

variable {I E ι : Type*} [Fintype I] [Fintype E] [Fintype ι] {N : ℕ+} {u v : E → I} {J : E → ℝ}
  {i j : Fin N} {p q b : I → ℝ} {P M : List (I → ℝ)}

theorem deriv_load (u v : E → I) (J : E → ℝ) (i j : Fin N) (p q : I → ℝ) (P M : List (I → ℝ))
    (s : ℝ) : HasDerivAt (fun r : ℝ => load u v J i j (r • p) q P M)
      (load u v J i j (s • p) q (p :: P) M) s := by
  simpa using hasDerivAt_load u v J i j 0 q p P M s

/-- The quotient of the insertions of `b :: P` and of `P`. -/
def quotient (u v : E → I) (J : E → ℝ) (i j : Fin N) (p q b : I → ℝ) (P : List (I → ℝ)) (s : ℝ) : ℝ :=
  load u v J i j (s • p) q (b :: P) [] / load u v J i j (s • p) q P []

theorem weigh_rays (hij : i ≠ j) (p q : I → ℝ) (P : List (I → ℝ)) (y : ℝ) :
    weigh (exchange (N := N) u v J) i (ray i j 1 p + ray i j (-1) q) (rays i j P []) y =
      (-Complex.I) ^ P.length * (load u v J i j (y • p) (y • q) P [] : ℂ) := by
  rw [weigh, ← load_real hij, ← cmean_const_mul]
  refine congrArg _ (funext fun σ => ?_)
  rw [tags_rays hij, signal_add, signal_plus hij, signal_minus hij, loaded, value_smul, value_smul,
    map_mul, Complex.conj_ofReal, List.length_nil, add_zero, mul_assoc]
  congr 3
  linear_combination (-(y : ℂ) * (value i j p σ + conj (value i j q σ))) * Complex.I_mul_I

variable [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)

include hij hJ

/-- Every linear inequality between the values of `1 / (s + c)` holds for the quotient. -/
theorem quotient_combine (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) (hP : ∀ f ∈ P, 0 ≤ f)
    (hpos : ∀ s : ℝ, 0 ≤ s → 0 < load u v J i j (s • p) q P []) {s l : ι → ℝ} (hs : ∀ n, 0 ≤ s n)
    (hl : ∀ c : ℝ, 0 < c → 0 ≤ ∑ n, l n / (s n + c)) :
    0 ≤ ∑ n, l n * quotient u v J i j p q b P (s n) := by
  have hstep (d : ℝ) (hd : 0 < d) : 0 ≤ ∑ n, l n * quotient u v J i j p q b P (s n + d) := by
    have hy (n : ι) : 0 < √(s n + d) := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hs n) hd)
    have hsq (n : ι) : √(s n + d) ^ 2 = s n + d := Real.sq_sqrt (add_pos_of_nonneg_of_pos (hs n) hd).le
    have hz (n : ι) : load u v J i j (√(s n + d) • p) (√(s n + d) • q) P [] ≠ 0 := by
      rw [load_common hij p q P (hy n), hsq]
      exact (mul_pos (pow_pos (hy n) _) (hpos _ (add_pos_of_nonneg_of_pos (hs n) hd).le)).ne'
    have h := combine_causal (admits_exchange (N := N) i u v hJ) (y := fun n => √(s n + d)) (l := l)
      (causal_add (ray_causal hij hp (s := 1) (by simp)) (ray_causal hij hq (s := -1) (by simp)))
      (ray_causal hij hb (s := 1) (by simp)) (rays_causal hij (M := []) hP (by simp)) hy
      (fun c hc => by
        have := hl (d + c) (add_pos_of_pos_of_nonneg hd hc)
        simpa only [hsq, add_assoc] using this)
      (fun n => by
        rw [weigh_rays hij]
        exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
          (Complex.ofReal_ne_zero.mpr (hz n)))
    refine h.trans_eq (Finset.sum_congr rfl fun n _ => ?_)
    congr 1
    have e1 : ray i j 1 b :: rays i j P [] = rays i j (b :: P) [] := rfl
    rw [e1, weigh_rays hij, weigh_rays hij, List.length_cons, pow_succ', mul_assoc, mul_div_assoc,
      mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)),
      ← Complex.ofReal_div, neg_mul, Complex.neg_im, neg_neg, Complex.I_mul_im, Complex.ofReal_re,
      load_common hij p q _ (hy n), load_common hij p q _ (hy n), hsq, quotient, List.length_cons]
    have h1 := (hy n).ne'
    have h2 := (hpos _ (add_pos_of_nonneg_of_pos (hs n) hd).le).ne'
    field_simp
    ring
  have hc (n : ι) : Tendsto (fun d : ℝ => quotient u v J i j p q b P (s n + d)) (𝓝[>] 0)
      (𝓝 (quotient u v J i j p q b P (s n))) := by
    have h : ContinuousAt (quotient u v J i j p q b P) (s n) :=
      (deriv_load u v J i j p q (b :: P) [] (s n)).continuousAt.div
        (deriv_load u v J i j p q P [] (s n)).continuousAt (hpos _ (hs n)).ne'
    have ha : Tendsto (fun d : ℝ => s n + d) (𝓝[>] 0) (𝓝 (s n)) := by
      simpa using ((continuous_const.add continuous_id).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)) (f := fun d : ℝ => s n + d)
    exact h.tendsto.comp ha
  exact ge_of_tendsto (tendsto_finsetSum _ fun n _ => (hc n).const_mul (l n))
    (eventually_nhdsWithin_of_forall hstep)

theorem quotient_convex (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) (hP : ∀ f ∈ P, 0 ≤ f)
    (hpos : ∀ s : ℝ, 0 ≤ s → 0 < load u v J i j (s • p) q P []) :
    ConvexOn ℝ (Ici 0) (quotient u v J i j p q b P) := by
  refine ⟨convex_Ici 0, fun x hx y hy α β hα hβ hαβ => ?_⟩
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have h := quotient_combine (u := u) (v := v) hij hJ hp hq hb hP hpos
    (s := ![x, y, α * x + β * y]) (l := ![α, β, -1])
    (fun n => by fin_cases n <;> simp <;> positivity) (fun c hc => by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : 0 < x + c := by linarith
      have h2 : 0 < y + c := by linarith
      have h3 : 0 < α * x + β * y + c := by positivity
      have hβ' : β = 1 - α := by linarith
      rw [div_add_div _ _ h1.ne' h2.ne', neg_div, ← sub_eq_add_neg, sub_nonneg,
        div_le_div_iff₀ h3 (mul_pos h1 h2), hβ']
      nlinarith [mul_nonneg (mul_nonneg hα (hβ' ▸ hβ)) (sq_nonneg (x - y))])
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  simp only [smul_eq_mul]
  linarith

theorem quotient_antitone (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) (hP : ∀ f ∈ P, 0 ≤ f)
    (hpos : ∀ s : ℝ, 0 ≤ s → 0 < load u v J i j (s • p) q P []) :
    AntitoneOn (quotient u v J i j p q b P) (Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have h := quotient_combine (u := u) (v := v) hij hJ hp hq hb hP hpos
    (s := ![x, y]) (l := ![1, -1]) (fun n => by fin_cases n <;> simp <;> positivity) (fun c hc => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [neg_div, ← sub_eq_add_neg, sub_nonneg]
      exact one_div_le_one_div_of_le (by linarith) (by linarith))
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith

omit hij hJ in
/-- A convex function lies above its tangent at the origin. -/
theorem tangent_convex {f : ℝ → ℝ} {f' : ℝ} (hf : ConvexOn ℝ (Ici 0) f) (hd : HasDerivAt f f' 0) {s : ℝ}
    (hs : 0 < s) : f 0 + s * f' ≤ f s := by
  have h := hf.le_slope_of_hasDerivAt (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.le) hs hd
  rw [slope_def_field, sub_zero, le_div_iff₀ hs] at h
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
