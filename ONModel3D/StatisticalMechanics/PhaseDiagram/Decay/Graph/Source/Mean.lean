module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Balance

/-! Complex means of products of planar labels on a finite graph. The mean of a table is
real by the reflection of one coordinate. A power of a combination of negative labels
expands into tables with nonnegative coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source

open MeasureTheory
open StatisticalMechanics.LeeYang (mean prior partition)
open LayerBridge.Capacity (exchange continuous_exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Product
open scoped ComplexConjugate

variable {I E B : Type*} [Fintype I] [Fintype E] [Fintype B] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {P M : Multiset (I → ℝ)} {F G : (I → Spin N) → ℂ}

/-- The complex mean of a finite graph. -/
def average (u v : E → I) (J : E → ℝ) (F : (I → Spin N) → ℂ) : ℂ :=
  (∫ σ, F σ * (Real.exp (exchange u v J σ) : ℂ) ∂prior I N) / (partition (exchange (N := N) u v J) : ℂ)

theorem integrable_weighted (hF : Continuous F) :
    Integrable (fun σ => F σ * (Real.exp (exchange u v J σ) : ℂ)) (prior I N) :=
  (hF.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_exchange (u := u) (v := v) (J := J) N)))).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem average_const_mul (c : ℂ) (F : (I → Spin N) → ℂ) :
    average u v J (fun σ => c * F σ) = c * average u v J F := by
  simp only [average, mul_assoc, integral_const_mul, mul_div_assoc]

theorem average_sum {A : Type*} (S : Finset A) {F : A → (I → Spin N) → ℂ}
    (hF : ∀ a ∈ S, Continuous (F a)) :
    average u v J (fun σ => ∑ a ∈ S, F a σ) = ∑ a ∈ S, average u v J (F a) := by
  simp only [average, Finset.sum_mul]
  rw [integral_finsetSum _ fun a ha => integrable_weighted (hF a ha), Finset.sum_div]

theorem average_re (hF : Continuous F) :
    (average u v J F).re = mean (exchange u v J) fun σ => (F σ).re := by
  have h := integral_re (integrable_weighted (u := u) (v := v) (J := J) hF)
  simp only [RCLike.re_to_complex, Complex.re_mul_ofReal] at h
  rw [average, Complex.div_ofReal_re, ← h, mean]

/-- The reflection of one coordinate. -/
def flip (j : Fin N) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  LinearIsometryEquiv.piLpCongrRight 2 fun k : Fin N =>
    if k = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem coord_flip (hij : i ≠ j) (s : Spin N) :
    coord i j (rotateSpin (flip j) s) = conj (coord i j s) := by
  have h (k : Fin N) : (rotateSpin (flip j) s).val k = if k = j then -s.val k else s.val k := by
    change (flip j s.val) k = _
    rw [flip, LinearIsometryEquiv.piLpCongrRight_apply]
    by_cases hk : k = j <;> simp [hk]
  rw [coord, coord, h, h, ite_eq_right hij, ite_eq_left rfl]
  simp

theorem labels_flip (hij : i ≠ j) (P M : Multiset (I → ℝ)) (σ : I → Spin N) :
    labels i j P M (rotateAll (flip j) σ) = conj (labels i j P M σ) := by
  have h (f : I → ℝ) : value i j f (rotateAll (flip j) σ) = conj (value i j f σ) := by
    simp only [value, rotateAll, coord_flip hij, map_sum, map_mul, Complex.conj_ofReal]
  simp only [labels, h, map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def]

/-- The complex mean of a table is the table. -/
theorem average_labels (hij : i ≠ j) (P M : Multiset (I → ℝ)) :
    average u v J (labels i j P M) = (table u v J i j P M : ℂ) := by
  have hc := continuous_labels i j P M
  apply Complex.ext
  · rw [average_re hc, Complex.ofReal_re]
    rfl
  · have h1 := average_re (u := u) (v := v) (J := J) (F := fun σ => -Complex.I * labels i j P M σ)
      (continuous_const.mul hc)
    have h2 : Continuous fun σ : I → Spin N => (-Complex.I * labels i j P M σ).re :=
      Complex.continuous_re.comp (continuous_const.mul hc)
    have h3 := mean_rotateAll (u := u) (v := v) (J := J) (flip j) h2
    simp only [labels_flip hij] at h3
    have h4 (z : ℂ) : (-Complex.I * conj z).re = -(-Complex.I * z).re := by simp
    simp only [h4, LayerBridge.Capacity.mean_neg] at h3
    rw [average_const_mul] at h1
    have h5 (z : ℂ) : (-Complex.I * z).re = z.im := by simp
    rw [h5] at h1
    rw [h1, Complex.ofReal_im]
    linarith only [h3]

/-- A complex combination of negative labels. -/
def outer (i j : Fin N) (g : B → I → ℝ) (y : B → ℂ) (σ : I → Spin N) : ℂ :=
  ∑ b, y b * conj (value i j (g b) σ)

theorem continuous_outer (i j : Fin N) (g : B → I → ℝ) (y : B → ℂ) :
    Continuous (outer i j g y) :=
  continuous_finsetSum _ fun b _ => continuous_const.mul
    (Complex.continuous_conj.comp (continuous_value i j (g b)))

/-- The expansion of a power of negative labels into tables. -/
theorem average_outer (hij : i ≠ j) (P : Multiset (I → ℝ)) (g : B → I → ℝ) (y : B → ℂ) (n : ℕ) :
    average u v J (fun σ => labels i j P 0 σ * outer i j g y σ ^ n) =
      ∑ s : Fin n → B, (∏ m, y (s m)) *
        (table u v J i j P (Finset.univ.val.map fun m => g (s m)) : ℂ) := by
  have he (σ : I → Spin N) : labels i j P 0 σ * outer i j g y σ ^ n =
      ∑ s : Fin n → B, (∏ m, y (s m)) *
        labels i j P (Finset.univ.val.map fun m => g (s m)) σ := by
    rw [outer, Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib]
    simp only [labels, Multiset.map_zero, Multiset.prod_zero, mul_one, Multiset.map_map,
      Function.comp_def]
    rw [Finset.prod]
    ring_nf
    rfl
  simp only [he]
  rw [average_sum (F := fun (s : Fin n → B) σ => (∏ m, y (s m)) *
    labels i j P (Finset.univ.val.map fun m => g (s m)) σ) _ fun s _ =>
      continuous_const.mul (continuous_labels i j _ _)]
  exact Finset.sum_congr rfl fun s _ => by rw [average_const_mul, average_labels hij]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source
end
