module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed moments of a logarithm which is bounded by several independent
sums at once. Each sum only has a first moment, but one term may be
taken from every sum. The remaining errors are logarithms of ratios with
mean at most one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Finset

variable {Λ κ I : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]

private theorem power_le (p : ℕ) {x : ℝ} (hx : 0 ≤ x) : x^p ≤ p.factorial * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx p
  have hp : (0:ℝ) < p.factorial := Nat.cast_pos.mpr p.factorial_pos
  rw [div_le_iff₀ hp] at h
  linarith only [h]

private theorem log_power (p : ℕ) {r : ℝ} (hr : 0 < r) : (max (Real.log r) 0)^p ≤ p.factorial * (1+r) := by
  refine (power_le p (le_max_right _ _)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rcases le_total (Real.log r) 0 with h | h
  · rw [max_eq_right h,Real.exp_zero]
    exact le_add_of_nonneg_right hr.le
  · rw [max_eq_left h,Real.exp_log hr]
    exact le_add_of_nonneg_left zero_le_one

/-- The bound does not depend on the law, only on the number of sums, of
their terms and of the ratios. -/
theorem moment_of_walls [Fintype I] {k M : ℕ} {D : ℝ} (hD : 0 ≤ D) {f : Λ → ℝ}
    {T : Fin (2*k) → Finset κ} (hT : ∀ s, (T s).Nonempty) (hM : ∀ s, (T s).card ≤ M)
    {S : Fin (2*k) → κ → Λ → ℝ} (hS : ∀ s v ω, 1 ≤ S s v ω)
    (hprod : ∀ c : Fin (2*k) → κ, (∀ s, c s ∈ T s) → Integrable (fun ω => ∏ s, S s (c s) ω) μ ∧
      (∫ ω, ∏ s, S s (c s) ω ∂μ) ≤ D^(2*k))
    {r : I → Λ → ℝ} (hr : ∀ i ω, 0 < r i ω) (hri : ∀ i, Integrable (r i) μ ∧ (∫ ω, r i ω ∂μ) ≤ 1)
    (hf : ∀ s ω, f ω ≤ (∑ v ∈ T s, S s v ω) + ∑ i, max (Real.log (r i ω)) 0)
    (hn : Integrable (fun ω => Real.exp (-f ω)) μ ∧ (∫ ω, Real.exp (-f ω) ∂μ) ≤ 1) :
    (∫ ω, |f ω|^k ∂μ) ≤ k.factorial +
      ((Fintype.card I + 1:ℝ)^(2*k) * (1 + Fintype.card I * ((2*k).factorial * 2)) + M^(2*k) * D^(2*k)) := by
  let Y (s : Fin (2*k)) (ω : Λ) := ∑ v ∈ T s, S s v ω
  let x (i : I) (ω : Λ) := max (Real.log (r i ω)) 0
  let Z (ω : Λ) := ∑ i, x i ω
  let P (ω : Λ) := ∏ s, Y s ω
  let c := Fintype.card I
  let H (ω : Λ) := (c+1:ℝ)^(2*k) * (1 + ∑ i, ((2*k).factorial:ℝ) * (1 + r i ω))
  have hx (i ω) : 0 ≤ x i ω := le_max_right _ _
  have hZ (ω) : 0 ≤ Z ω := sum_nonneg fun i _ => hx i ω
  have hY (s ω) : 1 ≤ Y s ω := by
    obtain ⟨v,hv⟩ := hT s
    exact (hS s v ω).trans (single_le_sum (f := fun v => S s v ω)
      (fun u _ => zero_le_one.trans (hS s u ω)) hv)
  have hP (ω) : 0 ≤ P ω := prod_nonneg fun s _ => zero_le_one.trans (hY s ω)
  have hZp (ω) : (1 + Z ω)^(2*k) ≤ H ω := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [Nat.mul_zero,pow_zero,H,one_mul]
      exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
        mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (hr i ω).le))
    · let y : Option I → ℝ := fun o => o.elim 1 fun i => x i ω
      have hy (o : Option I) : 0 ≤ y o := by
        cases o
        · exact zero_le_one
        · exact hx _ ω
      obtain ⟨p,hp⟩ : ∃ p, 2*k = p+1 := ⟨2*k-1,by omega⟩
      have h := pow_sum_div_card_le_sum_pow (s := (univ : Finset (Option I))) (f := y) (fun o _ => hy o) p
      have hc : ((univ : Finset (Option I)).card:ℝ) = c+1 := by
        rw [card_univ,Fintype.card_option]
        push_cast
        rfl
      have hs : (∑ o, y o) = 1 + Z ω := by
        rw [Fintype.sum_option]
        rfl
      have hs' : (∑ o, y o ^ (p+1)) = 1 + ∑ i, x i ω ^ (p+1) := by
        rw [Fintype.sum_option]
        simp only [y,Option.elim_none,one_pow,Option.elim_some]
      rw [hc,hs,hs',div_le_iff₀ (by positivity)] at h
      have hb : (1 + ∑ i, x i ω ^ (p+1)) ≤ 1 + ∑ i, ((2*k).factorial:ℝ) * (1 + r i ω) := by
        refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
        rw [← hp]
        exact log_power (2*k) (hr i ω)
      have h0 : 0 ≤ 1 + ∑ i, x i ω ^ (p+1) :=
        add_nonneg zero_le_one (sum_nonneg fun i _ => pow_nonneg (hx i ω) _)
      have hq : (c+1:ℝ)^p ≤ (c+1:ℝ)^(2*k) := pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by omega)
      calc
        _ = (1 + Z ω)^(p+1) := by rw [hp]
        _ ≤ (1 + ∑ i, x i ω ^ (p+1)) * (c+1:ℝ)^p := h
        _ ≤ (1 + ∑ i, ((2*k).factorial:ℝ) * (1 + r i ω)) * (c+1:ℝ)^(2*k) :=
          mul_le_mul hb hq (by positivity) (h0.trans hb)
        _ = H ω := mul_comm _ _
  have hpos (ω) : (max (f ω) 0)^k ≤ H ω + P ω := by
    have h₀ : 0 ≤ max (f ω) 0 := le_max_right _ _
    have hs (s) : max (f ω) 0 ≤ Y s ω * (1 + Z ω) := by
      have h₁ : Z ω ≤ Y s ω * Z ω := le_mul_of_one_le_left (hZ ω) (hY s ω)
      have h₂ := hf s ω
      have h₃ : 0 ≤ Y s ω := zero_le_one.trans (hY s ω)
      refine max_le ?_ (mul_nonneg h₃ (add_nonneg zero_le_one (hZ ω)))
      change f ω ≤ Y s ω + Z ω at h₂
      linarith only [h₁,h₂]
    have h := prod_le_prod₀ (s := (univ : Finset (Fin (2*k)))) (fun _ _ => h₀) fun s _ => hs s
    rw [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
    have hH : 0 ≤ H ω := (pow_nonneg (add_nonneg zero_le_one (hZ ω)) _).trans (hZp ω)
    have h' : ((max (f ω) 0)^k)^2 ≤ P ω * H ω := by
      rw [← pow_mul,mul_comm k 2]
      exact h.trans (mul_le_mul_of_nonneg_left (hZp ω) (hP ω))
    have h'' : P ω * H ω ≤ (H ω + P ω)^2 := by nlinarith only [hH,hP ω,mul_nonneg hH (hP ω)]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq (h'.trans h'') (add_nonneg hH (hP ω)))
  have habs (ω) : |f ω|^k ≤ k.factorial * Real.exp (-f ω) + (H ω + P ω) := by
    have hH : 0 ≤ H ω := (pow_nonneg (add_nonneg zero_le_one (hZ ω)) _).trans (hZp ω)
    rcases le_total 0 (f ω) with h | h
    · rw [abs_of_nonneg h]
      have hh := hpos ω
      rw [max_eq_left h] at hh
      exact hh.trans (le_add_of_nonneg_left (by positivity))
    · rw [abs_of_nonpos h]
      exact (power_le k (neg_nonneg.mpr h)).trans (le_add_of_nonneg_right (add_nonneg hH (hP ω)))
  have hPe (ω) : P ω = ∑ c ∈ Fintype.piFinset T, ∏ s, S s (c s) ω := prod_univ_sum _ _
  have hPi : Integrable P μ := by
    refine (integrable_finsetSum (Fintype.piFinset T) fun c hc =>
      (hprod c (Fintype.mem_piFinset.mp hc)).1).congr (.of_forall fun ω => (hPe ω).symm)
  have hPm : (∫ ω, P ω ∂μ) ≤ M^(2*k) * D^(2*k) := by
    simp only [hPe]
    rw [integral_finsetSum _ fun c hc => (hprod c (Fintype.mem_piFinset.mp hc)).1]
    refine (sum_le_sum fun c hc => (hprod c (Fintype.mem_piFinset.mp hc)).2).trans ?_
    rw [sum_const,nsmul_eq_mul,Fintype.card_piFinset]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hD _)
    have hcard : (∏ s, (T s).card) ≤ M^(2*k) :=
      (prod_le_prod fun s _ => hM s).trans_eq (by rw [prod_const,card_univ,Fintype.card_fin])
    exact_mod_cast hcard
  have hone (i : I) : Integrable (fun ω => ((2*k).factorial:ℝ) * (1 + r i ω)) μ :=
    Integrable.const_mul (f := fun ω => 1 + r i ω) ((integrable_const (1:ℝ)).add (hri i).1) _
  have hsi : Integrable (fun ω => ∑ i, ((2*k).factorial:ℝ) * (1 + r i ω)) μ :=
    integrable_finsetSum _ fun i _ => hone i
  have hHi : Integrable H μ := ((integrable_const (1:ℝ)).add hsi).const_mul _
  have hHm : (∫ ω, H ω ∂μ) ≤ (c+1:ℝ)^(2*k) * (1 + c * ((2*k).factorial * 2)) := by
    rw [integral_const_mul,integral_add (integrable_const _) hsi,integral_const,probReal_univ,one_smul,
      integral_finsetSum _ fun i _ => hone i]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    refine (sum_le_sum (g := fun _ => ((2*k).factorial:ℝ) * 2) fun i _ => ?_).trans_eq ?_
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [integral_add (integrable_const _) (hri i).1,integral_const,probReal_univ,one_smul]
      linarith only [(hri i).2]
    · rw [sum_const,card_univ,nsmul_eq_mul]
  have he := hn.1.const_mul (k.factorial:ℝ)
  have h0 : 0 ≤ᵐ[μ] fun ω => |f ω|^k := .of_forall fun ω => pow_nonneg (abs_nonneg _) _
  refine (integral_mono_of_nonneg h0 (he.add (hHi.add hPi)) (.of_forall habs)).trans ?_
  rw [integral_add' he (hHi.add hPi),integral_add' hHi hPi,integral_const_mul]
  refine add_le_add ?_ (add_le_add hHm hPm)
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hn.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
