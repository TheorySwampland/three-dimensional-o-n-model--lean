module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Compare
public import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The weight of the open paths is a convex increasing function of every single
amplitude, since it is a power series with nonnegative coefficients. In
infinite volume this gives the continuity of the marked kernel in the amplitude
at a site which is not an end of the path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Function MeasureTheory Set
open FixedCenter.Large.Wick
open Mark (mass mass_pos pin continuous_mass continuous_pin)

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {f g : (V → ℝ) → ℝ} {i k : V}

/-- Nonnegative functions which are convex and increasing in the amplitude at i,
for all nonnegative amplitudes at the other sites. -/
structure Grows (i : V) (f : (V → ℝ) → ℝ) : Prop where
  nonneg : ∀ r, (∀ x, 0 ≤ r x) → 0 ≤ f r
  convex : ∀ r, (∀ x, 0 ≤ r x) → ConvexOn ℝ (Ici 0) fun t => f (update r i t)
  mono : ∀ r, (∀ x, 0 ≤ r x) → MonotoneOn (fun t => f (update r i t)) (Ici 0)

theorem convexOn_integral {h : ℝ → ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hi : ∀ t, IntervalIntegrable (fun u => h u t) volume 0 b)
    (hc : ∀ u ∈ Icc 0 b, ConvexOn ℝ (Ici 0) (h u)) :
    ConvexOn ℝ (Ici 0) fun t => ∫ u in (0:ℝ)..b, h u t := by
  refine ⟨convex_Ici 0, fun t ht s hs c d hc0 hd0 hcd => ?_⟩
  simp only [smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hi t).const_mul c) ((hi s).const_mul d)]
  exact intervalIntegral.integral_mono_on hb (hi _) (((hi t).const_mul c).add ((hi s).const_mul d))
    fun u hu => (hc u hu).2 ht hs hc0 hd0 hcd

theorem monotoneOn_integral {h : ℝ → ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hi : ∀ t, IntervalIntegrable (fun u => h u t) volume 0 b)
    (hc : ∀ u ∈ Icc 0 b, MonotoneOn (h u) (Ici 0)) :
    MonotoneOn (fun t => ∫ u in (0:ℝ)..b, h u t) (Ici 0) := fun t ht s hs hts =>
  intervalIntegral.integral_mono_on hb (hi t) (hi s) fun u hu => hc u hu ht hs hts

omit [Fintype V] in
theorem Grows.sweep_ne (hf : Continuous f) (h : Grows i f) (hk : k ≠ i) : Grows i (sweep k f) := by
  have he (r : V → ℝ) (t : ℝ) : sweep k f (update r i t) =
      r k * ∫ u in (0:ℝ)..r k, f (update (update r k u) i t) := by
    simp only [sweep, update_of_ne hk, update_comm hk]
  have hc (r : V → ℝ) (t : ℝ) : Continuous fun u : ℝ => f (update (update r k u) i t) :=
    hf.comp ((continuous_line k r).update i continuous_const)
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · refine mul_nonneg (hr k) (intervalIntegral.integral_nonneg (hr k) fun u hu => ?_)
    exact h.nonneg _ (update_nonneg' hr hu.1)
  · simp only [he]
    exact (convexOn_integral (hr k) (fun t => (hc r t).intervalIntegrable _ _)
      fun u hu => h.convex _ (update_nonneg' hr hu.1)).smul (hr k)
  · simp only [he]
    exact fun t ht s hs hts => mul_le_mul_of_nonneg_left (monotoneOn_integral (hr k)
      (fun t => (hc r t).intervalIntegrable _ _)
        (fun u hu => h.mono _ (update_nonneg' hr hu.1)) ht hs hts) (hr k)

omit [Fintype V] in
theorem Grows.sweep_self (hf : Continuous f) (h : Grows i f) : Grows i (sweep i f) := by
  let ψ (r : V → ℝ) (t : ℝ) : ℝ := ∫ u in (0:ℝ)..1, f (update r i (t * u))
  have he (r : V → ℝ) (t : ℝ) : sweep i f (update r i t) = t * (t * ψ r t) := by
    have h1 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun s => f (update r i s)) t
    simp only [sweep, update_self, update_idem]
    rw [mul_zero, mul_one, smul_eq_mul] at h1
    rw [← h1]
  have hi (r : V → ℝ) (t : ℝ) : IntervalIntegrable (fun u => f (update r i (t * u))) volume 0 1 :=
    (hf.comp ((continuous_line i r).comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hc (r : V → ℝ) (hr : ∀ x, 0 ≤ r x) : ConvexOn ℝ (Ici 0) (ψ r) := by
    refine convexOn_integral zero_le_one (hi r) fun u hu => ?_
    refine ⟨convex_Ici 0, fun t ht s hs c d hc0 hd0 hcd => ?_⟩
    have h2 := (h.convex r hr).2 (mem_Ici.mpr (mul_nonneg ht hu.1))
      (mem_Ici.mpr (mul_nonneg hs hu.1)) hc0 hd0 hcd
    simp only [smul_eq_mul] at h2 ⊢
    rwa [show (c * t + d * s) * u = c * (t * u) + d * (s * u) by ring]
  have hm (r : V → ℝ) (hr : ∀ x, 0 ≤ r x) : MonotoneOn (ψ r) (Ici 0) :=
    monotoneOn_integral zero_le_one (hi r) fun u hu t ht s hs hts =>
      h.mono r hr (mem_Ici.mpr (mul_nonneg ht hu.1)) (mem_Ici.mpr (mul_nonneg hs hu.1))
        (mul_le_mul_of_nonneg_right hts hu.1)
  have h0 (r : V → ℝ) (hr : ∀ x, 0 ≤ r x) (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : 0 ≤ ψ r t :=
    intervalIntegral.integral_nonneg zero_le_one fun u hu =>
      h.nonneg _ (update_nonneg' hr (mul_nonneg ht hu.1))
  have hid : ConvexOn ℝ (Ici (0:ℝ)) fun t => t := convexOn_id (convex_Ici 0)
  have hm1 (r : V → ℝ) (hr : ∀ x, 0 ≤ r x) : MonotoneOn (fun t => t * ψ r t) (Ici 0) :=
    fun t ht s hs hts => mul_le_mul hts (hm r hr ht hs hts) (h0 r hr t ht) hs
  have hc1 (r : V → ℝ) (hr : ∀ x, 0 ≤ r x) : ConvexOn ℝ (Ici 0) fun t => t * ψ r t :=
    hid.mul (hc r hr) (fun t ht => ht) (fun t ht => h0 r hr t ht)
      (monotoneOn_id.monovaryOn (hm r hr))
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · refine mul_nonneg (hr i) (intervalIntegral.integral_nonneg (hr i) fun u hu => ?_)
    exact h.nonneg _ (update_nonneg' hr hu.1)
  · simp only [he]
    exact hid.mul (hc1 r hr) (fun t ht => ht) (fun t ht => mul_nonneg ht (h0 r hr t ht))
      (monotoneOn_id.monovaryOn (hm1 r hr))
  · simp only [he]
    exact fun t ht s hs hts => mul_le_mul hts (hm1 r hr ht hs hts)
      (mul_nonneg ht (h0 r hr t ht)) hs

omit [Fintype V] in
theorem Grows.sweep (hf : Continuous f) (h : Grows i f) (k : V) :
    Grows i (FixedCenter.Large.Wick.sweep k f) := by
  by_cases hk : k = i
  · subst hk
    exact h.sweep_self hf
  · exact h.sweep_ne hf hk

omit [Fintype V] in
theorem Grows.sum {ι : Type*} (S : Finset ι) {F : ι → (V → ℝ) → ℝ} {c : ι → ℝ}
    (hc : ∀ x, 0 ≤ c x) (h : ∀ x, Grows i (F x)) : Grows i fun r => ∑ x ∈ S, c x * F x r := by
  classical
  refine ⟨fun r hr => Finset.sum_nonneg fun x _ => mul_nonneg (hc x) ((h x).nonneg r hr),
    fun r hr => ?_, fun r hr t ht s hs hts => Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left ((h x).mono r hr ht hs hts) (hc x)⟩
  induction S using Finset.induction_on with
  | empty => simpa using convexOn_const (0:ℝ) (convex_Ici (0:ℝ))
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (((h a).convex r hr).smul (hc a)).add ih

/-- The open paths are convex and increasing in every amplitude. -/
theorem Grows.path {G : V → (V → ℝ) → ℝ} (hJ : ∀ x y, 0 ≤ J x y) (hG : ∀ k, Continuous (G k))
    (h : ∀ k, Grows i (G k)) (k : V) : Grows i (FixedCenter.Large.Wick.path J G k) := by
  have hw (n : ℕ) (k : V) : Grows i (walk J G n k) := by
    induction n generalizing k with
    | zero => exact (h k).sweep (hG k) k
    | succ n ih =>
      exact (Grows.sum Finset.univ (hJ k) ih).sweep
        (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_walk hG n x)) k
  have hs (r : V → ℝ) := (summable_walk (J := J) hG k r).hasSum
  refine ⟨fun r hr => tsum_nonneg fun n => (hw n k).nonneg r hr, fun r hr => ?_,
    fun r hr t ht s hs' hts => ?_⟩
  · refine ⟨convex_Ici 0, fun t ht s hs' c d hc0 hd0 hcd => ?_⟩
    simp only [smul_eq_mul]
    exact hasSum_le (fun n => ((hw n k).convex r hr).2 ht hs' hc0 hd0 hcd) (hs _)
      (((hs _).mul_left c).add ((hs _).mul_left d))
  · exact hasSum_le (fun n => (hw n k).mono r hr ht hs' hts) (hs _) (hs _)

/-- The partition function is convex and increasing in every amplitude. -/
theorem grows_mass {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {ℓ : V → ℝ}
    (hs : ∀ x y, J x y = J y x) (hJ : ∀ i j, 0 ≤ J i j) (hd : ∀ i, J i i = 0)
    (hℓ : ∀ i, 0 ≤ ℓ i) (i : V) : Grows i (mass J ℓ) := by
  have hstrain (r : V → ℝ) (hr : ∀ x, 0 ≤ r x) : 0 ≤ strain J ℓ r i :=
    add_nonneg (mul_nonneg (hℓ i) (word_nonneg hJ hℓ hr _)) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hJ i j) (mul_nonneg (hr j) (word_nonneg hJ hℓ hr _)))
  have hder (r : V → ℝ) (t : ℝ) : HasDerivAt (fun t => mass J ℓ (update r i t))
      (mass J ℓ (update r i t) * strain J ℓ (update r i t) i) t := by
    have h := hasDerivAt_mass hs ℓ (update r i t) i
    simpa only [update_idem, update_self] using h
  refine ⟨fun r _ => (mass_pos r).le, fun r hr => ?_, fun r hr => ?_⟩
  · have he (t : ℝ) : mass J ℓ (update r i t) = ∑ s : V → ℤˣ, (2 ^ Fintype.card V)⁻¹ *
        Real.exp ((energy J (signed s (update r i 0)) + ∑ j, ℓ j * signed s (update r i 0) j) +
          t * (((s i : ℤ) : ℝ) * (ℓ i + ∑ j, J i j * (update r i 0 j * ((s j : ℤ) : ℝ))))) := by
      rw [← Finset.mul_sum, mass, Mark.signSum, div_eq_inv_mul]
      refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
      rw [one_mul]
      refine congrArg Real.exp ?_
      let b (t : ℝ) := energy J (signed s (update r i t)) + ∑ j, ℓ j * signed s (update r i t) j
      let c := ((s i : ℤ) : ℝ) * (ℓ i + ∑ j, J i j * (update r i 0 j * ((s j : ℤ) : ℝ)))
      have h1 (t : ℝ) : HasDerivAt b c t := by
        have h2 := Mark.hasDerivAt_signSum (J := J) (ℓ := ℓ) hs
        have h3 (t : ℝ) (j : V) : signed s (update r i t) j =
            update (signed s r) i (((s i : ℤ) : ℝ) * t) j := congrFun (signed_update s r i t) j
        have h4 : HasDerivAt (fun t : ℝ => ((s i : ℤ) : ℝ) * t) ((s i : ℤ) : ℝ) t := by
          simpa using (hasDerivAt_id' t).const_mul ((s i : ℤ) : ℝ)
        have h5 : HasDerivAt (fun z => energy J (update (signed s r) i z))
            (∑ y, J i y * update (signed s r) i (((s i : ℤ) : ℝ) * t) y) (((s i : ℤ) : ℝ) * t) := by
          have := hasDerivAt_energy hs (update (signed s r) i (((s i : ℤ) : ℝ) * t)) i
            (((s i : ℤ) : ℝ) * t)
          simpa only [update_idem] using this
        have h6 : HasDerivAt (fun z => ∑ j, ℓ j * update (signed s r) i z j)
            (ℓ i) (((s i : ℤ) : ℝ) * t) := by
          have := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
            (hasDerivAt_update_apply (signed s r) i j (((s i : ℤ) : ℝ) * t)).const_mul (ℓ j)
          simpa using this
        have h7 := (h5.comp t h4).add (h6.comp t h4)
        have h8 : b = fun t => energy J (update (signed s r) i (((s i : ℤ) : ℝ) * t)) +
            ∑ j, ℓ j * update (signed s r) i (((s i : ℤ) : ℝ) * t) j := by
          funext t
          simp only [b, h3]
          rw [signed_update]
        rw [h8]
        refine h7.congr_deriv ?_
        have h9 : ∑ y, J i y * update (signed s r) i (((s i : ℤ) : ℝ) * t) y =
            ∑ j, J i j * (update r i 0 j * ((s j : ℤ) : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = i
          · subst hj
            rw [hd, zero_mul, zero_mul]
          · rw [update_of_ne hj, update_of_ne hj, signed]
            ring
        rw [h9]
        ring
      have h2 : b t = b 0 + t * c := by
        have h3 : ∀ u, HasDerivAt (fun u => b u - u * c) 0 u := fun u => by
          exact ((h1 u).fun_sub ((hasDerivAt_id' u).mul_const c)).congr_deriv (by ring)
        have h4 := is_const_of_deriv_eq_zero (fun u => (h3 u).differentiableAt)
          (fun u => (h3 u).deriv) t 0
        simp only [zero_mul, sub_zero] at h4
        linarith only [h4]
      exact h2
    simp only [he]
    have hconv (A B : ℝ) : ConvexOn ℝ (Ici (0:ℝ)) fun t => Real.exp (A + t * B) := by
      have h1 := (convexOn_exp.comp_affineMap (AffineMap.lineMap A (A + B))).subset
        (subset_univ (Ici (0:ℝ))) (convex_Ici 0)
      refine h1.congr fun t _ => ?_
      simp only [comp_apply, AffineMap.lineMap_apply]
      refine congrArg Real.exp ?_
      simp
      ring
    refine ⟨convex_Ici 0, fun t ht u hu c d hc0 hd0 hcd => ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 := (hconv (energy J (signed s (update r i 0)) + ∑ j, ℓ j * signed s (update r i 0) j)
      (((s i : ℤ) : ℝ) * (ℓ i + ∑ j, J i j * (update r i 0 j * ((s j : ℤ) : ℝ))))).2
        ht hu hc0 hd0 hcd
    simp only [smul_eq_mul] at h1
    have hp : (0:ℝ) ≤ (2 ^ Fintype.card V)⁻¹ := by positivity
    linarith only [mul_le_mul_of_nonneg_left h1 hp]
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hder r t).continuousAt.continuousWithinAt)
      (fun t _ => (hder r t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hder r t).deriv]
    exact mul_nonneg (mass_pos _).le (hstrain _ (update_nonneg' hr (le_of_lt ht)))

/-- The weight of the marked paths is convex and increasing in every amplitude. -/
theorem grows_marked {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {ℓ : V → ℝ}
    (hs : ∀ x y, J x y = J y x) (hJ : ∀ i j, 0 ≤ J i j) (hd : ∀ i, J i i = 0)
    (hℓ : ∀ i, 0 ≤ ℓ i) (i j k : V) :
    Grows i (FixedCenter.Large.Wick.path J (pin (mass J ℓ) j) k) := by
  refine Grows.path hJ (continuous_pin continuous_mass j) (fun k => ?_) k
  unfold pin
  split_ifs
  · exact grows_mass hs hJ hd hℓ i
  · exact ⟨fun _ _ => le_rfl, fun _ _ => convexOn_const 0 (convex_Ici 0), fun _ _ _ _ _ _ _ => le_rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
