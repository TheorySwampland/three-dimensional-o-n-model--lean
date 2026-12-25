module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Lateral

/-! The three bounds of plateau/row.md (1) for the transverse two-point function in a
longitudinal field: positivity from a second plane, the row sum from the rotation
identity, and the pointwise bound from one further negative source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open Filter MeasureTheory
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value labels continuous_value continuous_labels table table_nonneg valueMap value_mem
  generator_coord exp_apply rotateAll value_rotate)
open FixedCenter.Large.Charge
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate Topology

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j k : Fin N}
  {f p q a b g : I → ℝ} {S : Finset I} {t : ℝ}

/-- A window of one real component. -/
def realMap (i : Fin N) (f : I → ℝ) : C(I → Spin N, ℂ) :=
  ⟨fun σ => ∑ x, (f x : ℂ) * ((σ x).val i : ℂ), continuous_finsetSum _ fun x _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply x))))⟩

theorem real_mem (hjk : j ≠ k) (hf : 0 ≤ f) :
    realMap j f ∈ cone (plane hjk).generator := by
  have h := smul_mem_cone ((cone _).add_mem (value_mem hjk hf)
    ((plane hjk).star_mem (value_mem hjk hf))) (r := 1 / 2) (by norm_num)
  refine (congrArg (· ∈ cone (plane hjk).generator) ?_).mp h
  ext σ
  change ((1 / 2 : ℝ) : ℂ) * (value j k f σ + conj (value j k f σ)) = _
  rw [Complex.add_conj, value, Complex.re_sum]
  simp only [Complex.re_ofReal_mul]
  simp [coord, realMap]

theorem real_mem_off (hjk : j ≠ k) (hij : i ≠ j) (hik : i ≠ k) (hf : 0 ≤ f) :
    realMap i f ∈ cone (plane hjk).generator := by
  have he : realMap i f = ∑ x, (f x : ℂ) • (plane hjk).generator (x, i) := by
    ext σ
    rw [ContinuousMap.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ContinuousMap.smul_apply, smul_eq_mul]
    exact congrArg _ ((plane hjk).coordinate_zero (c := i) (by simp [plane, hij, hik]) (σ x).val).symm
  rw [he]
  exact (cone _).sum_mem fun x _ => smul_mem_cone (mem_cone _ _) (hf x)

theorem realMap_dot (j : Fin N) (x : I) (σ : I → Spin N) :
    realMap j (dot x) σ = ((σ x).val j : ℂ) := by
  classical
  change ∑ y, _ = _
  rw [Finset.sum_eq_single x]
  · simp [dot]
  · intro y _ hy; simp [dot, hy]
  · simp

theorem realMap_cut (i : Fin N) (S : Finset I) (f : I → ℝ) (s : ℝ) (σ : I → Spin N) :
    realMap i (s • cut S f) σ = ((s * part i S f σ : ℝ) : ℂ) := by
  classical
  change ∑ y, _ = _
  simp only [part, cut, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Complex.ofReal_sum]
  rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ S), Finset.sum_eq_zero
    (s := Finset.univ.filter (· ∉ S)) fun y hy => by simp [(Finset.mem_filter.mp hy).2], add_zero,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun y hy => by simp [hy]; ring

theorem lateral_nonneg (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hJ : ∀ e, 0 ≤ J e)
    (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) (x y : I) :
    0 ≤ lateral (gibbs (exchange u v J)) i j S f t x y := by
  have h := cone_mean_nonneg (u := u) (v := v) hjk hJ ((cone _).mul_mem ((cone _).mul_mem
    (real_mem hjk (dot_nonneg x)) (real_mem hjk (dot_nonneg y))) (exp_mem_cone
      (real_mem_off hjk hij hik (f := (t * √2) • cut S f)
        (smul_nonneg (by positivity) (cut_nonneg hf)))))
  rw [lateral, integral_gibbs_real]
  refine div_nonneg (mul_nonneg zero_le_two (h.trans_eq ?_)) (integral_nonneg fun σ => by positivity)
  refine congrArg (fun F => (cmean (exchange u v J) F).re) (funext fun σ => ?_)
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, exp_apply, realMap_dot, realMap_dot,
    realMap_cut]
  push_cast
  rfl

/-- The rotation identity of the plane in the presence of the sources. -/
theorem load_ward (hij : i ≠ j) (g : I → ℝ) (s : ℝ) (a : I → ℝ) :
    load u v J i j (s • g) (s • g) [a] [] =
      s * (load u v J i j (s • g) (s • g) [a] [g] - load u v J i j (s • g) (s • g) [a, g] []) := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  let A : ℝ → (I → Spin N) → ℂ := fun θ σ => Complex.exp (θ * Complex.I) * value i j a σ *
    Complex.exp (Complex.exp (θ * Complex.I) * value i j (s • g) σ +
      conj (Complex.exp (θ * Complex.I) * value i j (s • g) σ))
  have hv (b : I → ℝ) : Continuous fun p : ℝ × (I → Spin N) => value i j b p.2 :=
    (continuous_value i j b).comp continuous_snd
  have hθ : Continuous fun p : ℝ × (I → Spin N) => Complex.exp (p.1 * Complex.I) := by fun_prop
  have hw := hθ.mul (hv (s • g))
  have hE := Complex.continuous_exp.comp (hw.add (Complex.continuous_conj.comp hw))
  have hA : Continuous fun p : ℝ × (I → Spin N) => A p.1 p.2 := (hθ.mul (hv a)).mul hE
  let B : ℝ → (I → Spin N) → ℂ := fun θ σ => (Complex.exp (θ * Complex.I) * Complex.I *
    value i j a σ + Complex.exp (θ * Complex.I) * value i j a σ *
      (Complex.exp (θ * Complex.I) * Complex.I * value i j (s • g) σ +
        conj (Complex.exp (θ * Complex.I) * Complex.I * value i j (s • g) σ))) *
    Complex.exp (Complex.exp (θ * Complex.I) * value i j (s • g) σ +
      conj (Complex.exp (θ * Complex.I) * value i j (s • g) σ))
  have hw' := (hθ.mul_const Complex.I).mul (hv (s • g))
  have hB : Continuous fun p : ℝ × (I → Spin N) => B p.1 p.2 :=
    (((hθ.mul_const Complex.I).mul (hv a)).add ((hθ.mul (hv a)).mul
      (hw'.add (Complex.continuous_conj.comp hw')))).mul hE
  have hd : ∀ θ σ, HasDerivAt (fun r => A r σ) (B θ σ) θ := by
    intro θ σ
    have h1 : HasDerivAt (fun r : ℝ => Complex.exp (r * Complex.I))
        (Complex.exp (θ * Complex.I) * Complex.I) θ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp
    have h2 := h1.mul_const (value i j (s • g) σ)
    have h3 := h2.add (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ h2)
    refine ((h1.mul_const (value i j a σ)).mul h3.cexp).congr_deriv ?_
    simp only [B]
    change _ + _ * (Complex.exp _ * (_ + conj _)) = _
    simp only [Pi.add_apply, Function.comp_apply]
    change _ * Complex.exp (_ + conj _) + _ * (Complex.exp (_ + conj _) * _) = _
    ring
  have h := hasDerivAt_cmean (𝕜 := ℝ) hH hA hB hd 0
  have hconst (θ : ℝ) : cmean (exchange u v J) (A θ) = cmean (exchange u v J) (A 0) := by
    have hA0 : Continuous (A 0) := hA.comp (Continuous.prodMk_right (0 : ℝ))
    rw [← cmean_rotate (((plane hij).single i).turn.rotation θ) hA0]
    refine congrArg _ (funext fun σ => ?_)
    simp [A, value_rotate]
  have hz : cmean (exchange u v J) (B 0) = 0 :=
    h.unique ((hasDerivAt_const (0 : ℝ) (cmean (exchange u v J) (A 0))).congr_of_eventuallyEq
      (.of_forall hconst))
  have he : B 0 = fun σ => Complex.I * (loaded i j (s • g) (s • g) [a] [] σ +
      s * (loaded i j (s • g) (s • g) [a, g] [] σ + -1 * loaded i j (s • g) (s • g) [a] [g] σ)) := by
    funext σ
    simp only [B, loaded, labels, value_smul]
    simp
    ring
  have hl := continuous_loaded (I := I) (N := N) i j (s • g) (s • g)
  have c1 : Continuous fun σ : I → Spin N => (-1 : ℂ) * loaded i j (s • g) (s • g) [a] [g] σ :=
    continuous_const.mul (hl _ _)
  have c2 : Continuous fun σ : I → Spin N => (s : ℂ) * (loaded i j (s • g) (s • g) [a, g] [] σ +
      (-1 : ℂ) * loaded i j (s • g) (s • g) [a] [g] σ) := continuous_const.mul ((hl _ _).add c1)
  rw [he, cmean_const_mul, cmean_add hH (hl _ _) c2, cmean_const_mul, cmean_add hH (hl _ _) c1,
    cmean_const_mul] at hz
  have hz' := congrArg Complex.re ((mul_eq_zero.mp hz).resolve_left Complex.I_ne_zero)
  simp only [Complex.add_re, Complex.re_ofReal_mul, neg_one_mul, Complex.neg_re,
    Complex.zero_re] at hz'
  simp only [load]
  linear_combination hz'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
