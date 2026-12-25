module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Triangle

/-! Tables of labels in the presence of two sources of opposite planar charge,
plateau/row.md: positivity, exchange of the two signs and differentiation in the
sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open MeasureTheory
open StatisticalMechanics.LeeYang (prior partition)
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value labels labelMap valueMap bondMap continuous_value continuous_labels label_mem
  value_mem bond_mem exp_apply)
open FixedCenter.Large.Charge
open scoped ComplexConjugate

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j : Fin N}
  {p q a b : I → ℝ} {P M : List (I → ℝ)}

/-- The labels `P`, `M` with the exponential of the two sources. -/
def loaded (i j : Fin N) (p q : I → ℝ) (P M : List (I → ℝ)) (σ : I → Spin N) : ℂ :=
  labels i j P M σ * Complex.exp (value i j p σ + conj (value i j q σ))

/-- The mean of the labels in the presence of the two sources. -/
def load (u v : E → I) (J : E → ℝ) (i j : Fin N) (p q : I → ℝ) (P M : List (I → ℝ)) : ℝ :=
  (cmean (exchange u v J) (loaded i j p q P M)).re

theorem continuous_loaded (i j : Fin N) (p q : I → ℝ) (P M : List (I → ℝ)) :
    Continuous (loaded i j p q P M) :=
  (continuous_labels i j _ _).mul (Complex.continuous_exp.comp ((continuous_value i j p).add
    (Complex.continuous_conj.comp (continuous_value i j q))))

theorem load_symm (u v : E → I) (J : E → ℝ) (i j : Fin N) (p q : I → ℝ) (P M : List (I → ℝ)) :
    load u v J i j p q P M = load u v J i j q p M P := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  rw [load, load, cmean_re hH (continuous_loaded ..), cmean_re hH (continuous_loaded ..)]
  refine congrArg (LeeYang.mean _) (funext fun σ => ?_)
  rw [← Complex.conj_re (loaded i j q p M P σ), loaded, loaded, map_mul, ← Complex.exp_conj,
    map_add, Complex.conj_conj, add_comm (conj _), labels, labels, map_mul, map_multiset_prod,
    map_multiset_prod, Multiset.map_map, Multiset.map_map, mul_comm (Multiset.prod _)]
  simp only [Function.comp_def, Complex.conj_conj]

/-- The two sources as a continuous function. -/
def sourceMap (i j : Fin N) (p q : I → ℝ) : C(I → Spin N, ℂ) :=
  valueMap i j p + star (valueMap i j q)

theorem source_mem (hij : i ≠ j) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    sourceMap i j p q ∈ cone (plane hij).generator :=
  (cone _).add_mem (value_mem hij hp) ((plane hij).star_mem (value_mem hij hq))

theorem cone_mean_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {f : C(I → Spin N, ℂ)}
    (hf : f ∈ cone (plane hij).generator) : 0 ≤ (cmean (exchange u v J) f).re := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  rw [cmean, Complex.div_ofReal_re]
  refine div_nonneg ?_ (LeeYang.partition_pos hH).le
  have h := (plane hij).integral_mem_nonneg ((cone _).mul_mem hf
    (exp_mem_cone (bond_mem (plane hij) u v hJ)))
  have he : (fun σ => (f * NormedSpace.exp (bondMap N u v J)) σ) =
      fun σ => f σ * (Real.exp (exchange u v J σ) : ℂ) := by
    funext σ
    rw [ContinuousMap.mul_apply, exp_apply, show bondMap N u v J σ =
      ((exchange u v J σ : ℝ) : ℂ) from rfl, Complex.ofReal_exp]
  rwa [he] at h

theorem load_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f) : 0 ≤ load u v J i j p q P M := by
  have h := cone_mean_nonneg (u := u) (v := v) hij hJ ((cone _).mul_mem
    (label_mem (P := (P : Multiset (I → ℝ))) (M := (M : Multiset (I → ℝ))) hij hP hM)
    (exp_mem_cone (source_mem hij hp hq)))
  have he : ⇑(labelMap i j (P : Multiset (I → ℝ)) (M : Multiset (I → ℝ)) *
      NormedSpace.exp (sourceMap i j p q)) = loaded i j p q P M := by
    funext σ
    rw [ContinuousMap.mul_apply, exp_apply]
    rfl
  rwa [he] at h

theorem one_le_load (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    1 ≤ load u v J i j p q [] [] := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  have h := cone_mean_nonneg (u := u) (v := v) hij hJ (exp_sub_term_mem (source_mem hij hp hq) 0)
  have he : ⇑(NormedSpace.exp (sourceMap i j p q) -
      ((Nat.factorial 0 : ℂ))⁻¹ • sourceMap i j p q ^ 0) =
      fun σ => loaded i j p q [] [] σ + (-1) * 1 := by
    funext σ
    rw [ContinuousMap.sub_apply, exp_apply]
    simp [loaded, labels, sourceMap, valueMap, sub_eq_add_neg]
  rw [he, cmean_add hH (continuous_loaded ..) (by fun_prop), cmean_const_mul, Complex.add_re] at h
  have h1 : cmean (exchange (N := N) u v J) (fun _ => (1 : ℂ)) = 1 := by
    simp only [cmean, one_mul]
    rw [show (∫ σ, (Real.exp (exchange (N := N) u v J σ) : ℂ) ∂prior I N) =
      ((partition (exchange (N := N) u v J) : ℝ) : ℂ) from integral_ofReal]
    exact div_self (Complex.ofReal_ne_zero.mpr (LeeYang.partition_pos hH).ne')
  rw [h1] at h
  simp only [mul_one, Complex.neg_re, Complex.one_re] at h
  have : (load u v J i j p q [] []) = (cmean (exchange u v J) (loaded i j p q [] [])).re := rfl
  linarith

theorem value_line (i j : Fin N) (p b : I → ℝ) (s : ℝ) (σ : I → Spin N) :
    value i j (p + s • b) σ = value i j p σ + s * value i j b σ := by
  simp only [value, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem hasDerivAt_load (u v : E → I) (J : E → ℝ) (i j : Fin N) (p q b : I → ℝ)
    (P M : List (I → ℝ)) (s : ℝ) :
    HasDerivAt (fun r : ℝ => load u v J i j (p + r • b) q P M)
      (load u v J i j (p + s • b) q (b :: P) M) s := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  have hv (f : I → ℝ) : Continuous fun x : ℝ × (I → Spin N) => value i j f x.2 :=
    (continuous_value i j f).comp continuous_snd
  have hl (S : List (I → ℝ)) : Continuous fun x : ℝ × (I → Spin N) => labels i j S M x.2 :=
    (continuous_labels i j _ _).comp continuous_snd
  have hc (S : List (I → ℝ)) : Continuous fun x : ℝ × (I → Spin N) =>
      loaded i j (p + x.1 • b) q S M x.2 := by
    simp only [loaded, value_line]
    exact (hl S).mul (Complex.continuous_exp.comp (((hv p).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul (hv b))).add
        (Complex.continuous_conj.comp (hv q))))
  have h := hasDerivAt_cmean (𝕜 := ℝ) hH (A := fun r => loaded i j (p + r • b) q P M)
    (B := fun r => loaded i j (p + r • b) q (b :: P) M) (hc P) (hc (b :: P)) (fun t σ => ?_) s
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
  · simp only [loaded, value_line]
    have h1 : HasDerivAt (fun r : ℝ => value i j p σ + r * value i j b σ + conj (value i j q σ))
        (value i j b σ) t := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (value i j b σ)).const_add
        (value i j p σ)).add_const (conj (value i j q σ))
    refine (h1.cexp.const_mul (labels i j P M σ)).congr_deriv ?_
    rw [labels, labels, ← Multiset.cons_coe, Multiset.map_cons, Multiset.prod_cons]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
