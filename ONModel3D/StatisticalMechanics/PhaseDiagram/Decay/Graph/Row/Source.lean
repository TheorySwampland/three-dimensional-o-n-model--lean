module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Outer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row.Angle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Definition
public import Mathlib.Analysis.SpecialFunctions.Choose

/-! The polynomials of replica/coefficient.md. The exponential of the negative window is
replaced by `(1 + conj (z W) / n) ^ n`, so that the mean of `P * exp (t * z v)` is a
polynomial in `t` with nonnegative coefficients. One further positive label gives a stable
pair, and the coefficients tend to the masses as `n` tends to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row

open Polynomial Filter
open MeasureTheory (integral_congr_ae)
open scoped Topology ComplexConjugate
open StatisticalMechanics.LeeYang (prior partition signal series_integral)
open LayerBridge.Capacity (exchange continuous_exchange)
open Product Graph.Source

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {P : Multiset (I → ℝ)} {W f p : I → ℝ}

/-- The table of `P` with `m` further labels `f` against the window `W`. -/
def filled (u v : E → I) (J : E → ℝ) (i j : Fin N) (W f : I → ℝ) (P : Multiset (I → ℝ)) (m : ℕ) :
    ℝ :=
  table u v J i j (P + Multiset.replicate m f) (Multiset.replicate (P.card + m) W)

/-- The polynomial in the source of `f`. -/
def poly (u v : E → I) (J : E → ℝ) (i j : Fin N) (W f : I → ℝ) (n : ℕ) (P : Multiset (I → ℝ)) :
    ℝ[X] :=
  ∑ m ∈ Finset.range (n + 1),
    monomial m (n.choose (P.card + m) / n ^ (P.card + m) / m.factorial * filled u v J i j W f P m)

theorem coeff_poly (n : ℕ) (P : Multiset (I → ℝ)) (m : ℕ) :
    (poly u v J i j W f n P).coeff m =
      n.choose (P.card + m) / n ^ (P.card + m) / m.factorial * filled u v J i j W f P m := by
  rw [poly, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) m]
  split
  · rfl
  · rename_i h
    rw [Nat.choose_eq_zero_of_lt (by simp at h; omega)]
    simp

theorem coeff_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hW : 0 ≤ W) (hf : 0 ≤ f)
    (hP : ∀ g ∈ P, 0 ≤ g) (n m : ℕ) : 0 ≤ (poly u v J i j W f n P).coeff m := by
  rw [coeff_poly]
  refine mul_nonneg (by positivity) (table_nonneg hij hJ (fun g hg => ?_) fun g hg => ?_)
  · rcases Multiset.mem_add.mp hg with h | h
    · exact hP g h
    · exact (Multiset.eq_of_mem_replicate h) ▸ hf
  · exact (Multiset.eq_of_mem_replicate hg) ▸ hW

/-- An exponential source of one positive window against `q` negative ones. -/
theorem average_source (hij : i ≠ j) (P : Multiset (I → ℝ)) (W f : I → ℝ) (c : ℂ) (q : ℕ) :
    average u v J (fun σ => labels i j P (Multiset.replicate q W) σ *
        Complex.exp (c * value i j f σ)) =
      if P.card ≤ q then c ^ (q - P.card) / (q - P.card).factorial *
        (filled u v J i j W f P (q - P.card) : ℂ) else 0 := by
  let w (σ : I → Spin N) := labels i j P (Multiset.replicate q W) σ *
    (Real.exp (exchange u v J σ) : ℂ)
  have hw : Continuous w := (continuous_labels i j _ _).mul (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_exchange (u := u) (v := v) (J := J) N)))
  have hZ : (partition (exchange (N := N) u v J) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := J) N)).ne'
  have hm (m : ℕ) : (∫ σ, value i j f σ ^ m * w σ ∂prior I N) =
      partition (exchange (N := N) u v J) *
        (table u v J i j (P + Multiset.replicate m f) (Multiset.replicate q W) : ℂ) := by
    rw [← average_labels hij, average, mul_div_cancel₀ _ hZ]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [w, labels, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate]
    ring
  have hz (m : ℕ) (hne : P.card + m ≠ q) :
      table u v J i j (P + Multiset.replicate m f) (Multiset.replicate q W) = 0 :=
    table_zero hij (by simpa using hne)
  have h := series_integral (continuous_value (N := N) i j f) hw c
  have he : average u v J (fun σ => labels i j P (Multiset.replicate q W) σ *
      Complex.exp (c * value i j f σ)) = (∑' m : ℕ, c ^ m / m.factorial *
        ∫ σ, value i j f σ ^ m * w σ ∂prior I N) / partition (exchange (N := N) u v J) := by
    rw [h, average]
    exact congrArg (· / _) (integral_congr_ae (.of_forall fun σ => by simp only [w]; ring))
  rw [he]
  split
  · rename_i hq
    rw [tsum_eq_single (q - P.card) fun m hne => by
      rw [hm, hz m (by omega), Complex.ofReal_zero, mul_zero, mul_zero], hm, filled,
      Nat.add_sub_cancel' hq]
    field_simp
  · rename_i hq
    rw [tsum_congr fun m => by rw [hm, hz m (by omega), Complex.ofReal_zero, mul_zero, mul_zero],
      tsum_zero, zero_div]

/-- The mean with first order factors of the negative window is the polynomial. -/
theorem average_poly (hij : i ≠ j) (n : ℕ) (P : Multiset (I → ℝ)) (W f : I → ℝ) (t : ℂ) :
    average u v J (fun σ => (-Complex.I) ^ P.card * labels i j P 0 σ *
        (1 + Complex.I / n * conj (value i j W σ)) ^ n *
          Complex.exp (t * (-Complex.I * value i j f σ))) = aeval t (poly u v J i j W f n P) := by
  have he (σ : I → Spin N) : (-Complex.I) ^ P.card * labels i j P 0 σ *
      (1 + Complex.I / n * conj (value i j W σ)) ^ n *
        Complex.exp (t * (-Complex.I * value i j f σ)) =
      ∑ q ∈ Finset.range (n + 1), ((-Complex.I) ^ P.card * (n.choose q * (Complex.I / n) ^ q)) *
        (labels i j P (Multiset.replicate q W) σ *
          Complex.exp ((-Complex.I * t) * value i j f σ)) := by
    rw [add_comm (1 : ℂ), add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [show t * (-Complex.I * value i j f σ) = -Complex.I * t * value i j f σ by ring]
    simp only [labels, Multiset.map_zero, Multiset.prod_zero, mul_one, Multiset.map_replicate,
      Multiset.prod_replicate, mul_pow, one_pow]
    ring
  simp only [he]
  rw [average_sum (F := fun q σ => ((-Complex.I) ^ P.card * (n.choose q * (Complex.I / n) ^ q)) *
    (labels i j P (Multiset.replicate q W) σ * Complex.exp ((-Complex.I * t) * value i j f σ))) _
      fun q _ => continuous_const.mul ((continuous_labels i j _ _).mul
        (continuous_const.mul (continuous_value i j f)).cexp)]
  simp only [average_const_mul, average_source hij, poly, map_sum, aeval_monomial]
  have hsplit (g : ℕ → ℂ) : (∑ q ∈ Finset.range (n + 1), if P.card ≤ q then g (q - P.card) else 0) =
      ∑ m ∈ Finset.range (n + 1), if P.card + m ≤ n then g m else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun q => q - P.card) (fun m => P.card + m) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Finset.mem_filter, Finset.mem_range] <;> intros <;> first | omega | trivial
  refine Eq.trans ?_ ((hsplit fun m => (n.choose (P.card + m) / n ^ (P.card + m) / m.factorial *
    filled u v J i j W f P m : ℝ) * t ^ m).trans ?_)
  · refine Finset.sum_congr rfl fun q _ => ?_
    split
    · rename_i hq
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hq
      rw [Nat.add_sub_cancel_left]
      have h1 : (-Complex.I) ^ P.card * Complex.I ^ (P.card + m) * (-Complex.I) ^ m = 1 := by
        rw [mul_right_comm, ← pow_add, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
      push_cast
      rw [div_pow, mul_pow]
      linear_combination ((n.choose (P.card + m) : ℂ) / n ^ (P.card + m) / m.factorial *
        filled u v J i j W f P m * t ^ m) * h1
    · rw [mul_zero]
  · refine Finset.sum_congr rfl fun m _ => ?_
    split
    · rfl
    · rename_i hm
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp

/-- The limit of the binomial weights. -/
theorem tendsto_weight (q : ℕ) :
    Tendsto (fun n : ℕ => (n.choose q : ℝ) / (n : ℝ) ^ q) atTop (𝓝 (1 / q.factorial)) := by
  have h := (isEquivalent_choose q).div (Asymptotics.IsEquivalent.refl
    (u := fun n : ℕ => (n : ℝ) ^ q) (l := atTop))
  refine h.symm.tendsto_nhds (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ^ q ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn.ne')
  simp only [Pi.div_apply]
  field_simp

/-- The coefficients tend to the masses. -/
theorem tendsto_coeff (P : Multiset (I → ℝ)) (m : ℕ) :
    Tendsto (fun n => (poly u v J i j W f n P).coeff m) atTop
      (𝓝 (mass u v J i j W (P + Multiset.replicate m f) / m.factorial)) := by
  simp only [coeff_poly]
  have h := ((tendsto_weight (P.card + m)).div_const (m.factorial : ℝ)).mul_const
    (filled u v J i j W f P m)
  convert h using 2
  rw [mass, Multiset.card_add, Multiset.card_replicate, filled]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row
end
