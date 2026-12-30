module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Slope
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-! Bounded mixed differences give iterated derivatives with the same bounds.
The difference quotients form a Cauchy family as the step goes to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference

open Filter Set
open scoped Topology

variable {a b ζ : ℝ} {K : ℕ} {C : ℕ → ℝ} {g : ℝ → ℝ}

private theorem quotient_limit (hs : Slopes a b (K+2) C ζ g) (hζ : 0 < ζ) {x : ℝ} (hx : a < x)
    (hx' : x < b) : ∃ y : ℝ, Tendsto (fun δ => quotient g δ x) (𝓝[>] 0) (𝓝 y) := by
  have hsmall (c : ℝ) (hc : 0 < c) : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < c :=
    eventually_mem_set.mpr (Ioo_mem_nhdsGT hc)
  have hc : Cauchy (map (fun δ => quotient g δ x) (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
    have hK : 0 < 4*(|C 2|+1) := by positivity
    obtain ⟨δ,⟨hδ,h₁⟩,⟨_,h₂⟩,⟨_,h₃⟩⟩ := ((hsmall ζ hζ).and ((hsmall ((b-x)/2) (by
      linarith only [hx'])).and (hsmall (ε/(4*(|C 2|+1))) (by positivity)))).exists
    rw [lt_div_iff₀ hK] at h₃
    have h₄ : C 2 * δ < ε/4 := by nlinarith only [h₃,le_abs_self (C 2),hδ]
    refine ⟨Metric.ball (quotient g δ x) (ε/2),?_,fun u hu v hv => ?_⟩
    · have hL : 0 < 8*(|C 1|+1) := by positivity
      change ∀ᶠ η in 𝓝[>] (0:ℝ), quotient g η x ∈ Metric.ball (quotient g δ x) (ε/2)
      filter_upwards [hsmall δ hδ,hsmall (ε*δ/(8*(|C 1|+1))) (by positivity)] with η hη hη'
      have h := compare hs hδ hη.1 hη.2.le h₁.le hx (by linarith only [h₂])
      have h₅ := hη'.2
      rw [lt_div_iff₀ hL] at h₅
      have h₆ : 2 * C 1 * (η/δ) < ε/4 := by
        rw [mul_div_assoc',div_lt_iff₀ hδ]
        nlinarith only [h₅,le_abs_self (C 1),hη.1]
      rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm]
      linarith only [h,h₄,h₆]
    have := dist_triangle_right u v (quotient g δ x)
    rw [Metric.mem_ball] at hu hv
    linarith only [this,hu,hv]
  exact cauchy_map_iff_exists_tendsto.mp hc

/-- One derivative costs one order. -/
theorem derive (hs : Slopes a b (K+2) C ζ g) (hζ : 0 < ζ) : ∃ g' : ℝ → ℝ,
    (∀ x, a < x → x < b → HasDerivAt g (g' x) x) ∧
      Slopes a b (K+1) (fun n => C (n+1)) ζ g' := by
  have hsmall (c : ℝ) (hc : 0 < c) : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < c :=
    eventually_mem_set.mpr (Ioo_mem_nhdsGT hc)
  have hex (x : ℝ) : ∃ y : ℝ, a < x → x < b →
      Tendsto (fun δ => quotient g δ x) (𝓝[>] 0) (𝓝 y) := by
    by_cases h : a < x ∧ x < b
    · obtain ⟨y,hy⟩ := quotient_limit hs hζ h.1 h.2
      exact ⟨y,fun _ _ => hy⟩
    exact ⟨0,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose g' hg' using hex
  have herr {δ x : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ ζ) (hx : a < x) (hx' : x + δ + δ < b) :
      |quotient g δ x - g' x| ≤ C 2 * δ := by
    have hlim := hg' x hx (by linarith only [hx',hδ])
    have h₁ : Tendsto (fun η : ℝ => 2 * C 1 * (η/δ) + C 2 * δ) (𝓝[>] 0) (𝓝 (C 2 * δ)) := by
      have h₀ : Tendsto (fun η : ℝ => 2 * C 1 * (η/δ) + C 2 * δ) (𝓝 0)
          (𝓝 (2 * C 1 * (0/δ) + C 2 * δ)) := by
        exact (((tendsto_id.div_const δ).const_mul _).add_const _)
      simpa using h₀.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hlim).abs) h₁ ?_
    filter_upwards [hsmall δ hδ] with η hη
    exact compare hs hδ hη.1 hη.2.le hδ' hx hx'
  refine ⟨g',fun x hx hx' => ?_,?_⟩
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hd : 0 < min ζ (min ((b-x)/2) (x-a)) :=
      lt_min hζ (lt_min (by linarith only [hx']) (by linarith only [hx]))
    have hbound : ∀ᶠ t in 𝓝[≠] (0:ℝ), |t⁻¹ • (g (x+t) - g x) - g' x| ≤ 2 * |C 2| * |t| := by
      have hball : ∀ᶠ t in 𝓝 (0:ℝ), |t| < min ζ (min ((b-x)/2) (x-a)) := by
        have := (continuous_abs (G := ℝ)).tendsto 0
        rw [abs_zero] at this
        exact this.eventually_lt_const hd
      filter_upwards [hball.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht₀
      obtain ⟨h₁,h₂,h₃⟩ := (lt_min_iff.trans (and_congr_right fun _ => lt_min_iff)).mp ht
      have hC := le_abs_self (C 2)
      rcases lt_or_gt_of_ne (show t ≠ 0 from ht₀) with hn | hp
      · let δ := -t
        have hδ : 0 < δ := neg_pos.mpr hn
        have ha : |t| = δ := abs_of_neg hn
        rw [ha] at h₁ h₂ h₃ ⊢
        have hq : t⁻¹ • (g (x+t) - g x) = quotient g δ (x-δ) := by
          have ht' : t = -δ := (neg_neg t).symm
          rw [ht',smul_eq_mul,quotient,sub_add_cancel,inv_neg]
          rw [show x + -δ = x - δ from rfl]
          ring
        have h₄ := second hs hδ h₁.le hδ h₁.le (x := x-δ) (by linarith only [h₃])
          (by linarith only [h₂,hδ])
        rw [sub_add_cancel] at h₄
        have h₅ : |quotient g δ x - quotient g δ (x-δ)| ≤ C 2 * δ := by
          rw [quotient,quotient,sub_add_cancel,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hδ),
            inv_mul_le_iff₀ hδ]
          exact h₄.trans_eq (by ring)
        have h₆ := herr hδ h₁.le hx (by linarith only [h₂])
        rw [hq]
        have h₇ := abs_sub_le (quotient g δ (x-δ)) (quotient g δ x) (g' x)
        rw [abs_sub_comm (quotient g δ (x-δ)) (quotient g δ x)] at h₇
        nlinarith only [h₇,h₅,h₆,hC,hδ]
      have ha : |t| = t := abs_of_pos hp
      rw [ha] at h₁ h₂ ⊢
      refine (herr hp h₁.le hx (by linarith only [h₂])).trans ?_
      nlinarith only [hC,hp,abs_nonneg (C 2)]
    have hz : Tendsto (fun t : ℝ => 2 * |C 2| * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have h₀ : Tendsto (fun t : ℝ => 2 * |C 2| * |t|) (𝓝 0) (𝓝 (2 * |C 2| * |0|)) :=
        ((continuous_abs.tendsto (0:ℝ)).const_mul _)
      simpa using h₀.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (hbound.mono fun t ht => by rwa [Real.dist_eq]) hz)
  intro l hl hs' x hx hx'
  let δ (n : ℕ) : ℝ := ζ / (n+1)
  have hδ₀ (n) : 0 < δ n := by unfold δ; positivity
  have hδζ (n) : δ n ≤ ζ := div_le_self hζ.le (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hδ : Tendsto δ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨((tendsto_const_div_atTop_nhds_zero_nat ζ).comp (tendsto_add_atTop_nat 1)).congr fun n => by
      simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
      rfl,.of_forall hδ₀⟩
  have hl₀ : 0 ≤ l.sum := List.sum_nonneg fun η hη => (hs' η hη).1.le
  have hlim := mixed_tendsto (ζ := ζ) (f := fun n => quotient g (δ n))
    (fun y hy hy' => (hg' y hy hy').comp hδ) l hs' hx hx'
  refine le_of_tendsto hlim.abs ?_
  have hfin := (hδ.mono_right nhdsWithin_le_nhds).eventually_lt_const
    (show 0 < b - (x + l.sum) by linarith only [hx'])
  filter_upwards [hfin] with n hn
  have h := hs (l ++ [δ n]) (by simpa using hl) (fun η hη => by
    rcases List.mem_append.mp hη with h | h
    · exact hs' η h
    rw [List.mem_singleton.mp h]
    exact ⟨hδ₀ n,hδζ n⟩) x hx (by simp only [List.sum_append,List.sum_singleton]; linarith only [hn])
  rw [mixed_append,List.length_append,List.length_singleton,List.prod_append,
    List.prod_singleton] at h
  change |mixed l (fun y => (δ n)⁻¹ * (g (y+δ n) - g y)) x| ≤ C (l.length+1) * l.prod
  rw [mixed_const_mul,abs_mul,abs_of_pos (inv_pos.mpr (hδ₀ n)),inv_mul_le_iff₀ (hδ₀ n)]
  exact h.trans_eq (by ring)

/-- Iterated derivatives up to the order K. -/
theorem smooth (hs : Slopes a b (K+1) C ζ g) (hζ : 0 < ζ) : ∀ k ≤ K, ∀ x, a < x → x < b →
    |iteratedDeriv k g x| ≤ C k ∧ (k < K → DifferentiableAt ℝ (iteratedDeriv k g) x) := by
  have key : ∀ k ≤ K, ∃ G : ℝ → ℝ, Slopes a b (K+1-k) (fun n => C (n+k)) ζ G ∧
      ∀ x, a < x → x < b → iteratedDeriv k g x = G x := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨g,hs,fun x _ _ => by rw [iteratedDeriv_zero]⟩
    | succ k ih =>
      intro hk
      obtain ⟨G,hG,he⟩ := ih (by omega)
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ K from hk)
      rw [show K+1-k = m+2 by omega] at hG
      obtain ⟨G',hd,hG'⟩ := derive hG hζ
      refine ⟨G',?_,fun x hx hx' => ?_⟩
      · rw [show K+1-(k+1) = m+1 by omega]
        intro l hl hl' x hx hx'
        have h : |mixed l G' x| ≤ C (l.length+1+k) * l.prod := hG' l hl hl' x hx hx'
        rwa [show l.length + 1 + k = l.length + (k+1) by ring] at h
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k g =ᶠ[𝓝 x] G :=
        (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ⟨hx,hx'⟩ : Ioo a b ∈ 𝓝 x)).mono
          fun y hy => he y hy.1 hy.2
      rw [hev.deriv_eq]
      exact (hd x hx hx').deriv
  intro k hk x hx hx'
  obtain ⟨G,hG,he⟩ := key k hk
  refine ⟨?_,fun hk' => ?_⟩
  · have h := hG [] (Nat.zero_le _) (by simp) x hx (by simpa using hx')
    rw [he x hx hx']
    simpa [mixed] using h
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ K from hk')
  rw [show K+1-k = m+2 by omega] at hG
  obtain ⟨G',hd,_⟩ := derive hG hζ
  have hev : iteratedDeriv k g =ᶠ[𝓝 x] G :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ⟨hx,hx'⟩ : Ioo a b ∈ 𝓝 x)).mono
      fun y hy => he y hy.1 hy.2
  exact (hd x hx hx').differentiableAt.congr_of_eventuallyEq hev

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference
