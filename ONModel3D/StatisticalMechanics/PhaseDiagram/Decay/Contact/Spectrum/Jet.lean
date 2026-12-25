module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Law
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Source

/-! The change of the fourth charge contact under one more bridge, plateau/score.md (4)
at zero field: at most a constant times the third power of the response times its
loss. The Taylor coefficients of the logarithmic derivative in the window are moments
of the roots in the direction of the site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open MeasureTheory
open LayerBridge.Capacity (exchange)
open StatisticalMechanics.LeeYang (mean Admits causal signal signal_add prior)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (sectionCoeff tags jet jet_eq)
open Product (value labels table table_zero mean_labels_zero ray ray_causal signal_plus signal_minus
  admits_exchange continuous_labels)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (causal_add)
open scoped ComplexConjugate

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j : Fin N}
  {S : Finset I} {f : I → ℝ}

/-- The direction of the site `b` with one sign and of the window `q` with the other. -/
def across (i j : Fin N) (b q : I → ℝ) : StatisticalMechanics.LeeYang.Axis I N → ℝ :=
  ray i j 1 b + ray i j (-1) q

/-- The coefficient of order `n` with `c` insertions of the window. -/
theorem section_eq (hij : i ≠ j) (b q : I → ℝ) (n c : ℕ) :
    sectionCoeff (exchange (N := N) u v J) i (across i j b q) (List.replicate c (ray i j 1 q)) n =
      (∑ m ∈ Finset.range (n + 1), if m + c = n - m then (n.choose m : ℝ) *
        ((-1) ^ (m + c) * table u v J i j (Multiset.replicate m b + Multiset.replicate c q)
          (Multiset.replicate (n - m) q)) else 0) / n.factorial := by
  have hH := LayerBridge.Capacity.continuous_exchange (u := u) (v := v) (J := J) N
  rw [sectionCoeff]
  congr 1
  let L (m : ℕ) (σ : I → Spin N) : ℂ := labels i j (Multiset.replicate m b + Multiset.replicate c q)
    (Multiset.replicate (n - m) q) σ
  have hL (m : ℕ) : Continuous (L m) := continuous_labels i j _ _
  have he (σ : I → Spin N) : signal i (across i j b q) σ ^ n *
      tags i (List.replicate c (ray i j 1 q)) σ =
        ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) * ((-Complex.I) ^ (n + c) * L m σ) := by
    have h1 : tags i (List.replicate c (ray i j 1 q)) σ = (-Complex.I * value i j q σ) ^ c := by
      simp only [tags, List.map_replicate, List.prod_replicate, signal_plus hij]
    rw [h1, across, signal_add, signal_plus hij, signal_minus hij, ← mul_add, mul_pow, mul_pow,
      add_pow, pow_add, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [L, labels, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate]
    ring
  rw [← cmean_re hH (by
    simp only [he]
    exact continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_const.mul (hL m)))]
  simp only [he]
  rw [cmean_sum _ hH (T := fun m σ => (n.choose m : ℂ) * ((-Complex.I) ^ (n + c) * L m σ))
    fun m => continuous_const.mul (continuous_const.mul (hL m)), Complex.re_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [cmean_const_mul, show ((n.choose m : ℂ)) = ((n.choose m : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  split_ifs with h
  · have h2 : (-Complex.I) ^ (n + c) = (((-1) ^ (m + c) : ℝ) : ℂ) := by
      rw [show n + c = 2 * (m + c) by have := Finset.mem_range.mp hm; omega, pow_mul, neg_sq,
        Complex.I_sq]
      push_cast; rfl
    rw [h2, cmean_const_mul, Complex.re_ofReal_mul, cmean_re hH (hL m)]
    rfl
  · rw [cmean_re hH (F := fun σ => (-Complex.I) ^ (n + c) * L m σ) (continuous_const.mul (hL m)),
      mean_labels_zero hij (by simpa using h), mul_zero]

/-- The number of ways is absorbed by the factorials. -/
theorem section_even (hij : i ≠ j) (b q : I → ℝ) (k c : ℕ) :
    sectionCoeff (exchange (N := N) u v J) i (across i j b q) (List.replicate c (ray i j 1 q))
      (2 * k + c) = (-1) ^ (k + c) * table u v J i j
        (Multiset.replicate k b + Multiset.replicate c q) (Multiset.replicate (k + c) q) /
          (k.factorial * (k + c).factorial) := by
  rw [section_eq hij, Finset.sum_eq_single k (fun m hm hmk => ite_eq_right (by
      have := Finset.mem_range.mp hm; omega)) (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
    ite_eq_left (by omega), show 2 * k + c - k = k + c by omega]
  have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + c by omega)
  rw [show 2 * k + c - k = k + c by omega] at h
  have h1 : ((2 * k + c).factorial : ℝ) = (2 * k + c).choose k * k.factorial * (k + c).factorial := by
    exact_mod_cast h.symm
  have h2 : ((2 * k + c).choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [h1]
  field_simp

theorem section_odd (hij : i ≠ j) (b q : I → ℝ) {n c : ℕ} (h : Odd (n + c)) :
    sectionCoeff (exchange (N := N) u v J) i (across i j b q) (List.replicate c (ray i j 1 q)) n = 0 := by
  rw [section_eq hij, Finset.sum_eq_zero, zero_div]
  intro m hm
  refine ite_eq_right fun h1 => ?_
  obtain ⟨r, hr⟩ := h
  have := Finset.mem_range.mp hm
  omega

/-- The relation between the first five coefficients. -/
theorem fourth_jet {a b C D : ℕ → ℝ} (ha : ∀ k, a (2 * k) = (-1) ^ k * C k / k.factorial)
    (ha' : ∀ k, a (2 * k + 1) = 0) (hb : ∀ k, b (2 * k + 1) = (-1) ^ (k + 1) * D k / k.factorial)
    (hb' : ∀ k, b (2 * k) = 0) (h0 : C 0 = 1) (hM : Moments a b) (hC1 : 0 ≤ C 1) (hC2 : 0 ≤ C 2)
    (hC3 : C 3 ≤ C 1 ^ 3) (hD : 0 ≤ D 0 * C 1 - D 1) :
    D 0 * C 4 - D 4 ≤ 100 * C 1 ^ 3 * (D 0 * C 1 - D 1) := by
  have a0 : a 0 = 1 := by simpa [h0] using ha 0
  have a1 : a 1 = 0 := ha' 0
  have a2 : a 2 = -C 1 := by simpa using ha 1
  have a3 : a 3 = 0 := ha' 1
  have a4 : a 4 = C 2 / 2 := by simpa [Nat.factorial] using ha 2
  have a5 : a 5 = 0 := ha' 2
  have a6 : a 6 = -C 3 / 6 := by have := ha 3; norm_num [Nat.factorial] at this; linarith
  have a7 : a 7 = 0 := ha' 3
  have a8 : a 8 = C 4 / 24 := by have := ha 4; norm_num [Nat.factorial] at this; linarith
  have a9 : a 9 = 0 := ha' 4
  have b0 : b 0 = 0 := hb' 0
  have b1 : b 1 = -D 0 := by simpa using hb 0
  have b2 : b 2 = 0 := hb' 1
  have b3 : b 3 = D 1 := by simpa using hb 1
  have b4 : b 4 = 0 := hb' 2
  have b5 : b 5 = -D 2 / 2 := by have := hb 2; norm_num [Nat.factorial] at this; linarith
  have b6 : b 6 = 0 := hb' 3
  have b7 : b 7 = D 3 / 6 := by have := hb 3; norm_num [Nat.factorial] at this; linarith
  have b8 : b 8 = 0 := hb' 4
  have b9 : b 9 = -D 4 / 24 := by have := hb 4; norm_num [Nat.factorial] at this; linarith
  have j0 : jet a b 0 = 0 := by rw [jet_eq]; simp [b0]
  have j1 : jet a b 1 = -D 0 := by rw [jet_eq]; simp [j0, b1]
  have j2 : jet a b 2 = 0 := by rw [jet_eq]; simp [Finset.sum_range_succ, j0, j1, b2, a1]
  have j3 : jet a b 3 = D 1 - D 0 * C 1 := by
    rw [jet_eq]; simp [Finset.sum_range_succ, j0, j1, j2, b3, a2]
  have j4 : jet a b 4 = 0 := by
    rw [jet_eq]; simp [Finset.sum_range_succ, j0, j1, j2, j3, b4, a1, a3]
  have j6 : jet a b 6 = 0 := by
    rw [jet_eq]; simp [Finset.sum_range_succ, j0, j1, j2, j3, j4, b6, a1, a3, a5]
  have j8 : jet a b 8 = 0 := by
    rw [jet_eq]; simp [Finset.sum_range_succ, j0, j1, j2, j3, j4, j6, b8, a1, a3, a5, a7]
  have j9 : jet a b 9 = -D 4 / 24 + D 0 * C 4 / 24 + (D 1 - D 0 * C 1) * C 3 / 6 -
      jet a b 5 * C 2 / 2 + jet a b 7 * C 1 := by
    rw [jet_eq]
    simp [Finset.sum_range_succ, j0, j1, j2, j3, j4, j6, j8, b9, a2, a4, a6, a8]
    ring
  obtain ⟨m5, m9, m7⟩ := hM
  rw [a1, a2, j3] at m7
  have k1 := mul_nonneg m5 hC2
  have k2 := mul_le_mul_of_nonneg_right m7 hC1
  have k3 := mul_le_mul_of_nonneg_left hC3 hD
  rw [j9] at m9
  nlinarith [k1, k2, k3, m9]

/-- The bound of the change of the fourth charge contact, in the Gibbs law. -/
theorem fourth_change [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ x, 0 ≤ f x) (x : I) :
    level (gibbs (N := N) (exchange u v J)) i j S f * touch (gibbs (exchange u v J)) i j S f {x} -
      corr (gibbs (N := N) (exchange u v J)) (fun σ => coord i j (σ x) ^ 4 * wave i j S f σ *
        conj (wave i j S f σ) ^ 5) / 120 ≤
      100 * reach (gibbs (exchange u v J)) i j S f x ^ 3 * loss (gibbs (exchange u v J)) i j S f x := by
  set q := cut S f with hq
  set b := dot x with hb
  have hq0 : 0 ≤ q := cut_nonneg hf
  have hb0 : 0 ≤ b := dot_nonneg x
  let C (k : ℕ) : ℝ := table (N := N) u v J i j (Multiset.replicate k b) (Multiset.replicate k q) /
    k.factorial
  let D (k : ℕ) : ℝ := table (N := N) u v J i j (Multiset.replicate k b + Multiset.replicate 1 q)
    (Multiset.replicate (k + 1) q) / (k + 1).factorial
  have hM := moments_of_admits (admits_exchange (N := N) i u v hJ) (e := across i j b q)
    (w := ray i j 1 q) (causal_add (ray_causal hij hb0 (by simp)) (ray_causal hij hq0 (by simp)))
    (ray_causal hij hq0 (by simp))
  have hF (k : ℕ) : load (N := N) u v J i j 0 q (List.replicate k b) [] = C k := by
    rw [load_zero hij, List.length_replicate, Multiset.coe_replicate]
  have hF1 (k : ℕ) : load (N := N) u v J i j 0 q (List.replicate k b ++ [q]) [] = D k := by
    rw [load_zero hij, List.length_append, List.length_replicate, List.length_singleton,
      ← Multiset.coe_add, Multiset.coe_replicate]
    rfl
  -- the tables as means in the Gibbs law
  have hC (k : ℕ) : corr (gibbs (N := N) (exchange u v J)) (fun σ => coord i j (σ x) ^ k *
      conj (wave i j S f σ) ^ k) / k.factorial = C k := by
    rw [← hF, load_zero' hij, List.length_replicate, corr_gibbs]
    refine congrArg (fun F => (cmean (exchange (N := N) u v J) F).re / _) (funext fun σ => ?_)
    rw [Multiset.coe_replicate, labels, Multiset.map_replicate, Multiset.map_replicate,
      Multiset.prod_replicate, Multiset.prod_replicate, wave_eq, coord_eq]
  have hD (k : ℕ) : corr (gibbs (N := N) (exchange u v J)) (fun σ => coord i j (σ x) ^ k *
      wave i j S f σ * conj (wave i j S f σ) ^ (k + 1)) / (k + 1).factorial = D k := by
    rw [← hF1, load_zero' hij, List.length_append, List.length_replicate, List.length_singleton,
      corr_gibbs]
    refine congrArg (fun F => (cmean (exchange (N := N) u v J) F).re / _) (funext fun σ => ?_)
    rw [← Multiset.coe_add, Multiset.coe_replicate, labels, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.map_replicate, Multiset.prod_replicate,
      Multiset.prod_replicate, wave_eq, coord_eq, Multiset.coe_singleton,
      Multiset.map_singleton, Multiset.prod_singleton]
  have hV : level (gibbs (N := N) (exchange u v J)) i j S f = D 0 := by
    rw [level_eq hij, ← hF1 0]; rfl
  have hw : reach (gibbs (N := N) (exchange u v J)) i j S f x = C 1 := by
    rw [reach_eq hij, ← hF 1]; rfl
  have hl : loss (gibbs (N := N) (exchange u v J)) i j S f x = D 0 * C 1 - D 1 := by
    have h1 := hD 1
    norm_num at h1
    rw [loss, hV, hw, ← h1]
  have hpow : C 3 ≤ C 1 ^ 3 := by
    have h := power_le (F := fun k s => load (N := N) u v J i j (0 + s • b) q
      (List.replicate k b) []) (fun k s => hasDerivAt_load u v J i j 0 q b _ [] s)
      (fun k s hs => load_nonneg hij hJ (add_smul_nonneg le_rfl hb0 hs) hq0
        (fun f hf => by rw [List.eq_of_mem_replicate hf]; exact hb0) (by simp))
      (fun k s hs => load_rayleigh hij hJ _ _ hb0 hb0
        (fun f hf => by rw [List.eq_of_mem_replicate hf]; exact hb0) (by simp))
      (by simpa using load_one hij q) 3
    simp only [zero_smul, add_zero, hF] at h
    exact h
  have h := fourth_jet (a := sectionCoeff (exchange (N := N) u v J) i (across i j b q) [])
    (b := sectionCoeff (exchange (N := N) u v J) i (across i j b q) [ray i j 1 q]) (C := C) (D := D)
    (fun k => by
      have := section_even (N := N) (u := u) (v := v) (J := J) hij b q k 0
      simp only [List.replicate_zero, add_zero, Multiset.replicate_zero] at this
      rw [this]
      simp only [C]
      field_simp)
    (fun k => section_odd (c := 0) hij b q (by simp))
    (fun k => by
      have := section_even (N := N) (u := u) (v := v) (J := J) hij b q k 1
      simp only [List.replicate_one] at this
      rw [this]
      simp only [D, Multiset.replicate_one]
      field_simp)
    (fun k => section_odd (c := 1) hij b q (by simp))
    (by rw [← hF 0]; exact load_one hij q) hM
    (by rw [← hF 1]; exact load_nonneg hij hJ le_rfl hq0 (by simpa using hb0) (by simp))
    (by rw [← hF 2]; exact load_nonneg hij hJ le_rfl hq0 (by simp [hb0]) (by simp))
    hpow (by rw [← hl]; exact loss_nonneg hij hJ hf x)
  have h4 : touch (gibbs (N := N) (exchange u v J)) i j S f {x} = C 4 := by
    rw [touch, Finset.sum_singleton, ← hC 4]
    norm_num [Nat.factorial]
  have h5 := hD 4
  norm_num [Nat.factorial] at h5
  rw [hV, h4, hw, hl, h5]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
