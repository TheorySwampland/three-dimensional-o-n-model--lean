module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Field

/-! The row sum and the pointwise bound of the transverse two-point function in a
longitudinal field, plateau/row.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open Filter MeasureTheory
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value labels continuous_value continuous_labels)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate Topology

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j k : Fin N}
  {f p q a b g : I → ℝ} {S : Finset I} {t : ℝ}

/-- A function with increasing derivative lies above its tangent. -/
theorem tangent_le {A A' A'' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt A (A' s) s)
    (h2 : ∀ s, HasDerivAt A' (A'' s) s) (h3 : ∀ s, 0 ≤ s → 0 ≤ A'' s) {r : ℝ} (hr : 0 ≤ r) :
    A 0 + r * A' 0 ≤ A r := by
  have hm : MonotoneOn A' (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun s _ => (h2 s).continuousAt.continuousWithinAt)
    (fun s _ => (h2 s).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [interior_Ici] at hs; rw [(h2 s).deriv]; exact h3 s (le_of_lt hs))
  have hd (s : ℝ) : HasDerivAt (fun s => A s - s * A' 0) (A' s - A' 0) s := by
    simpa using (h1 s).fun_sub ((hasDerivAt_id s).mul_const (A' 0))
  have hn : MonotoneOn (fun s => A s - s * A' 0) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        rw [(hd s).deriv]
        exact sub_nonneg.mpr (hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hs)) (le_of_lt hs)))
  have := hn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
  simp only [zero_mul, sub_zero] at this
  linarith

theorem inv_bound {K w G x e : ℝ} (hw : 0 < w) (h : w⁻¹ * K ≤ (x + w⁻¹ * G) * e) :
    K ≤ (x * w + G) * e := by
  have h' := mul_le_mul_of_nonneg_left h hw.le
  rwa [mul_inv_cancel_left₀ hw.ne', show w * ((x + w⁻¹ * G) * e) = (x * w + G) * e by
    field_simp] at h'

theorem value_cut (i j : Fin N) (S : Finset I) (f : I → ℝ) (σ : I → Spin N) :
    value i j (cut S f) σ = ∑ y ∈ S, (f y : ℂ) * value i j (dot y) σ := by
  rw [← wave_eq, wave]
  exact Finset.sum_congr rfl fun y _ => by rw [coord_eq]

theorem load_sum (p q a : I → ℝ) (S : Finset I) (f : I → ℝ) :
    ∑ y ∈ S, f y * (load u v J i j p q [a] [dot y] - load u v J i j p q [a, dot y] []) =
      load u v J i j p q [a] [cut S f] - load u v J i j p q [a, cut S f] [] := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  have hs (P M : I → List (I → ℝ)) (F : (I → Spin N) → ℂ)
      (h : ∀ σ, F σ = ∑ y ∈ S, (f y : ℂ) * loaded i j p q (P y) (M y) σ) :
      ∑ y ∈ S, f y * load u v J i j p q (P y) (M y) = (cmean (exchange u v J) F).re := by
    have hc (y : I) : Continuous fun σ : I → Spin N => (f y : ℂ) * loaded i j p q (P y) (M y) σ :=
      continuous_const.mul (continuous_loaded ..)
    rw [funext h, cmean_sum S hH hc, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [cmean_const_mul, Complex.re_ofReal_mul, load]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hs (fun _ => [a]) (fun y => [dot y]) (loaded i j p q [a] [cut S f]) fun σ => ?_,
    hs (fun y => [a, dot y]) (fun _ => []) (loaded i j p q [a, cut S f] []) fun σ => ?_, load, load]
  · simp only [loaded, labels, Multiset.map_coe, Multiset.prod_coe, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [value_cut]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  · simp only [loaded, labels, Multiset.coe_singleton, Multiset.map_singleton,
      Multiset.prod_singleton]
    rw [value_cut]
    simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring

variable (hij : i ≠ j)

include hij

/-- The response is linear in the only source. -/
theorem load_linear (q b a : I → ℝ) (r : ℝ) : load u v J i j 0 (q + r • b) [a] [] =
    load u v J i j 0 q [a] [] + r * load u v J i j 0 b [a] [] := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  have hc (q : I → ℝ) := continuous_labels (I := I) (N := N) i j ([a] : List (I → ℝ))
    (Multiset.replicate 1 q)
  have c1 : Continuous fun σ : I → Spin N => (r : ℂ) * labels i j ([a] : List (I → ℝ))
    (Multiset.replicate 1 b) σ := continuous_const.mul (hc b)
  simp only [load_zero' hij, List.length_singleton, Nat.factorial_one, Nat.cast_one, div_one]
  rw [← Complex.re_ofReal_mul, ← cmean_const_mul, ← Complex.add_re, ← cmean_add hH (hc q) c1]
  refine congrArg (fun F => (cmean (exchange u v J) F).re) (funext fun σ => ?_)
  simp only [labels]
  simp [value_line]
  ring

theorem load_scale (q a : I → ℝ) (r : ℝ) :
    load u v J i j 0 (r • q) [a] [] = r * load u v J i j 0 q [a] [] := by
  have h := load_linear (u := u) (v := v) (J := J) hij 0 q a r
  have h0 := load_linear (u := u) (v := v) (J := J) hij 0 0 a 1
  simp only [smul_zero, add_zero, one_mul] at h0
  rw [zero_add] at h
  linarith

variable [Nonempty I] (hJ : ∀ e, 0 ≤ J e)

include hJ

theorem load_cross (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) {r : ℝ} (hr : 0 ≤ r) :
    r * load u v J i j p q [a] [b] ≤
      (load u v J i j 0 q [a] [] + r * load u v J i j 0 b [a] []) *
        (load u v J i j p q [] [] * Real.exp (r * load u v J i j 0 p [b] [])) := by
  have hq' (s : ℝ) (hs : 0 ≤ s) := add_smul_nonneg hq hb hs
  have h1 := tangent_le (hasDerivAt_load' u v J i j p q b [a] [])
    (hasDerivAt_load' u v J i j p q b [a] [b])
    (fun s hs => load_nonneg hij hJ hp (hq' s hs) (by simpa using ha) (by simpa using hb)) hr
  simp only [zero_smul, add_zero] at h1
  have h0 : 0 ≤ load u v J i j p q [a] [] := load_nonneg hij hJ hp hq (by simpa using ha) (by simp)
  have h2 := load_row (u := u) (v := v) hij hJ hp (hq' r hr) ha
  rw [load_linear hij] at h2
  have h3 := load_growth (u := u) (v := v) hij hJ hq hp hb hr
  rw [load_symm, load_symm u v J i j q p [] []] at h3
  have hs : 0 ≤ load u v J i j 0 q [a] [] + r * load u v J i j 0 b [a] [] := by
    rw [← load_linear hij]
    exact load_nonneg hij hJ le_rfl (hq' r hr) (by simpa using ha) (by simp)
  exact (by linarith : _ ≤ load u v J i j p (q + r • b) [a] []).trans
    (h2.trans (mul_le_mul_of_nonneg_left h3 hs))

theorem lateral_row (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) (x : I) :
    ∑ y ∈ S, lateral (gibbs (exchange u v J)) i j S f t x y * f y ≤
      reach (gibbs (exchange u v J)) i j S f x := by
  have hp := field_nonneg (S := S) hf ht
  have hL := one_pos.trans_le (one_le_load (u := u) (v := v) hij hJ hp hp)
  have he : ∑ y ∈ S, lateral (gibbs (exchange u v J)) i j S f t x y * f y =
      (load u v J i j (field S f t) (field S f t) [dot x] [cut S f] -
        load u v J i j (field S f t) (field S f t) [dot x, cut S f] []) /
          load u v J i j (field S f t) (field S f t) [] [] := by
    rw [← load_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by rw [lateral_eq]; ring
  rw [he, div_le_iff₀ hL, reach_eq hij]
  rcases ht.eq_or_lt with rfl | ht
  · have h0 : field S f 0 = 0 := by simp [field]
    rw [h0, load_one hij, mul_one, load_zero' hij, load_zero' hij]
    refine le_of_eq ?_
    have h1 : (cmean (exchange u v J) fun σ => labels i j ([dot x, cut S f] : List (I → ℝ))
        (Multiset.replicate [dot x, cut S f].length 0) σ) = 0 := by
      have : (fun σ : I → Spin N => labels i j ([dot x, cut S f] : List (I → ℝ))
        (Multiset.replicate [dot x, cut S f].length 0) σ) = fun σ => (0 : ℂ) * 0 := by
        funext σ
        simp [labels, value]
      rw [this, cmean_const_mul, zero_mul]
    rw [h1, Complex.zero_re, zero_div, sub_zero, load, List.length_singleton, Nat.factorial_one,
      Nat.cast_one, div_one]
    refine congrArg (fun F => (cmean (exchange u v J) F).re) (funext fun σ => ?_)
    simp [loaded, labels, value]
  · have hτ : 0 < t / √2 := div_pos ht (by positivity)
    have hw := load_ward (u := u) (v := v) (J := J) hij (cut S f) (t / √2) (dot x)
    have hr := load_row (u := u) (v := v) hij hJ hp hp (dot_nonneg x)
    rw [field, load_scale hij, hw, mul_assoc] at hr
    exact le_of_mul_le_mul_left hr hτ

theorem lateral_le (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) (x y : I) :
    lateral (gibbs (exchange u v J)) i j S f t x y ≤ Real.exp 1 *
      (kernel (gibbs (exchange u v J)) i j x y + t ^ 2 *
        (reach (gibbs (exchange u v J)) i j S f x * reach (gibbs (exchange u v J)) i j S f y)) := by
  have hp := field_nonneg (S := S) hf ht
  have hL := one_pos.trans_le (one_le_load (u := u) (v := v) hij hJ hp hp)
  have hG : kernel (gibbs (exchange u v J)) i j x y = load u v J i j 0 (dot y) [dot x] [] := by
    rw [load_zero' hij, kernel, corr_gibbs]
    simp [labels, coord_eq]
  have hG0 := kernel_nonneg (u := u) (v := v) hij hJ x y
  have hw (z : I) : load u v J i j 0 (field S f t) [dot z] [] =
      t / √2 * reach (gibbs (exchange u v J)) i j S f z := by
    rw [field, load_scale hij, reach_eq hij]
  have hw0 (z : I) := mul_nonneg (div_nonneg ht (Real.sqrt_nonneg 2))
    (reach_nonneg (u := u) (v := v) (S := S) hij hJ hf z)
  set K := lateral (gibbs (exchange u v J)) i j S f t x y with hK
  set G := kernel (gibbs (exchange u v J)) i j x y
  set wx := t / √2 * reach (gibbs (exchange u v J)) i j S f x with hwx
  set wy := t / √2 * reach (gibbs (exchange u v J)) i j S f y with hwy
  have hc (r : ℝ) (hr : 0 ≤ r) : r * K ≤ (wx + r * G) * Real.exp (r * wy) := by
    have h := load_cross (u := u) (v := v) hij hJ hp hp (dot_nonneg x) (dot_nonneg y) hr
    rw [hw, hw, ← hG] at h
    have hn : 0 ≤ load u v J i j (field S f t) (field S f t) [dot x, dot y] [] :=
      load_nonneg hij hJ hp hp (by simpa using ⟨dot_nonneg x, dot_nonneg y⟩) (by simp)
    rw [hK, lateral_eq, ← mul_div_assoc, div_le_iff₀ hL]
    nlinarith [mul_nonneg hr hn]
  have hww : wx * wy ≤ t ^ 2 * (reach (gibbs (exchange u v J)) i j S f x *
      reach (gibbs (exchange u v J)) i j S f y) := by
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr := mul_nonneg (reach_nonneg (u := u) (v := v) (S := S) hij hJ hf x)
      (reach_nonneg (u := u) (v := v) (S := S) hij hJ hf y)
    rw [hwx, hwy, show ∀ α β : ℝ, t / √2 * α * (t / √2 * β) = t ^ 2 / √2 ^ 2 * (α * β) by
      intro α β; ring, h2]
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg t]) hr
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  rcases (hw0 y).eq_or_lt with hz | hz
  · have hKG : K ≤ G := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h := hc ((wx + 1) / ε) (by have := hw0 x; positivity)
      rw [← hwy] at hz
      rw [← hz, mul_zero, Real.exp_zero, mul_one] at h
      have hx : 0 < wx + 1 := by have := hw0 x; linarith
      have h' : (wx + 1) / ε * (K - G) ≤ wx := by linarith
      have h'' := mul_le_mul_of_nonneg_left h' hε.le
      rw [← mul_assoc, mul_div_cancel₀ _ hε.ne'] at h''
      by_contra hlt
      nlinarith
    have : 0 ≤ wx * wy := mul_nonneg (hw0 x) (hw0 y)
    nlinarith
  · have h := hc wy⁻¹ (inv_nonneg.mpr hz.le)
    rw [inv_mul_cancel₀ hz.ne'] at h
    refine (inv_bound hz h).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
