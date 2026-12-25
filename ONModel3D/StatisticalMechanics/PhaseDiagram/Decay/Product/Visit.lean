module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Triangle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Selection

/-! The one-visit matrix of non-gaussianity/traceaxis/active.md, (1), for an
averaged double label and an arbitrary real combination of ordinary labels, for
every number of components. It is the Laguerre inequality of a stable
polynomial in the direction of the double label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open Filter MeasureTheory
open scoped Topology ComplexConjugate
open StatisticalMechanics.LeeYang (mean partition prior signal beam Axis)
open LayerBridge.Capacity (exchange continuous_exchange)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (reading rayleigh_causal factors)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (tags)
open QuantumFieldTheory.SpinField.Critical.Charge.Multi (integral_selected)
open FixedCenter.Large.Charge

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {p f : I → ℝ}

omit [Fintype I] in
theorem exchange_rotateAll (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (σ : I → Spin N) :
    exchange u v J (rotateAll U σ) = exchange u v J σ :=
  Finset.sum_congr rfl fun e _ => congrArg (J e * ·) (U.inner_map_map _ _)

/-- Positive labels against the exponential of a combination of negative labels. -/
theorem reading_exponential (hij : i ≠ j) (k : ℕ) :
    reading (exchange u v J) i [] (ray i j (-1) f) (List.replicate k (ray i j 1 p)) =
      (-1) ^ k * table u v J i j (Multiset.replicate k p) (Multiset.replicate k f) /
        k.factorial := by
  let H := exchange (N := N) u v J
  have hH : Continuous H := continuous_exchange (u := u) (v := v) (J := J) N
  have hp := continuous_value (N := N) i j p
  have hf := continuous_value (N := N) i j f
  let X (σ : I → Spin N) : ℂ := (-Complex.I * value i j p σ) ^ k * Complex.exp (H σ : ℂ)
  let Y (σ : I → Spin N) : ℂ := -Complex.I * conj (value i j f σ)
  have hX : Continuous X := ((continuous_const.mul hp).pow k).mul
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp hH))
  have hY : Continuous Y := continuous_const.mul (Complex.continuous_conj.comp hf)
  let turn (a : Circle) := rotateAll (I := I)
    (((plane hij).single i).turn.rotation (Complex.arg (a : ℂ)))
  have ha (a : Circle) : Complex.exp (Complex.arg (a : ℂ) * Complex.I) = a := by
    have := Complex.norm_mul_exp_arg_mul_I (a : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at this
  have hs := integral_selected (μ := prior I N) (turn := turn) (X := X) (Y := Y) k
    (fun a => measurePreserving_pi _ _ (f := fun _ => rotateSpin _)
      fun _ => rotateSpin_measurePreserving _) hX hY
    (fun a σ => by
      simp only [X, turn, H, exchange_rotateAll, value_rotate hij, ha]
      ring)
    (fun a σ => by
      simp only [Y, turn, value_rotate hij, ha, map_mul]
      ring)
  have hre {F : (I → Spin N) → ℂ} (hF : Continuous F) :
      mean H (fun σ => (F σ).re) =
        (∫ σ, F σ * Complex.exp (H σ : ℂ) ∂prior I N).re / partition H := by
    have hc : Continuous fun σ => F σ * Complex.exp (H σ : ℂ) :=
      hF.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp hH))
    have hi := integral_re (hc.integrable_of_hasCompactSupport (μ := prior I N)
      (.of_compactSpace _))
    simp only [RCLike.re_to_complex] at hi
    rw [mean, ← hi]
    congr 2
    funext σ
    rw [← Complex.ofReal_exp, mul_comm (F σ), Complex.re_ofReal_mul, mul_comm]
  have ht (σ : I → Spin N) : tags i (List.replicate k (ray i j 1 p)) σ =
      (-Complex.I * value i j p σ) ^ k := by
    rw [tags, List.map_replicate, List.prod_replicate, signal_plus hij]
  have hl (σ : I → Spin N) : (-Complex.I * value i j p σ) ^ k * Y σ ^ k =
      (((-1) ^ k : ℝ) : ℂ) * labels i j (Multiset.replicate k p) (Multiset.replicate k f) σ := by
    simp only [labels, Multiset.map_replicate, Multiset.prod_replicate, Y]
    rw [← mul_pow, ← mul_pow, Complex.ofReal_pow, ← mul_pow]
    congr 1
    push_cast
    linear_combination (value i j p σ * conj (value i j f σ)) * Complex.I_sq
  have h1 : reading H i [] (ray i j (-1) f) (List.replicate k (ray i j 1 p)) =
      (∫ σ, X σ * Complex.exp (Y σ) ∂prior I N).re / partition H := by
    rw [reading]
    simp only [factors, List.map_nil, List.prod_nil, one_mul, ht, signal_minus hij]
    rw [hre (F := fun σ => (-Complex.I * value i j p σ) ^ k *
      Complex.exp (-Complex.I * conj (value i j f σ)))
      (((continuous_const.mul hp).pow k).mul (Complex.continuous_exp.comp hY))]
    congr 3
    funext σ
    simp only [X, Y]
    ring
  have h2 : (-1) ^ k * table u v J i j (Multiset.replicate k p) (Multiset.replicate k f) =
      (∫ σ, X σ * Y σ ^ k ∂prior I N).re / partition H := by
    rw [table, ← LayerBridge.Capacity.mean_const_mul]
    simp only [← Complex.re_ofReal_mul]
    rw [hre (F := fun σ => (((-1) ^ k : ℝ) : ℂ) *
      labels i j (Multiset.replicate k p) (Multiset.replicate k f) σ)
      (continuous_const.mul (continuous_labels i j _ _))]
    congr 3
    funext σ
    rw [← hl]
    simp only [X]
    ring
  change reading H i [] _ _ = _
  rw [h1, h2, hs, Complex.div_natCast_re, div_right_comm]

/-- The one-visit matrix on a finite ferromagnetic graph, active.md (1). -/
theorem one_visit [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hp : 0 ≤ p) (f : I → ℝ) :
    table u v J i j {p, p} {f, f} / 2 ≤ table u v J i j {p} {f} ^ 2 := by
  have h := rayleigh_causal (l := []) (k := []) (v := ray i j (-1) f) (admits_exchange i u v hJ)
    (by simp [ray]) (ray_causal hij hp (s := 1) (by simp)) (ray_causal hij hp (s := 1) (by simp))
    (by simp) (by simp)
  have e0 := reading_exponential (u := u) (v := v) (J := J) (p := p) (f := f) hij 0
  have e1 := reading_exponential (u := u) (v := v) (J := J) (p := p) (f := f) hij 1
  have e2 := reading_exponential (u := u) (v := v) (J := J) (p := p) (f := f) hij 2
  have hz : table (N := N) u v J i j 0 0 = 1 := by
    have := LayerBridge.Capacity.mean_const (continuous_exchange (u := u) (v := v) (J := J) N) 1
    simpa [table, labels] using this
  simp only [List.replicate, Multiset.replicate_zero, hz, pow_zero, Nat.factorial, Nat.cast_one,
    div_one, mul_one] at e0
  simp only [List.replicate, Multiset.replicate_one, pow_one, Nat.factorial, Nat.cast_one,
    div_one, neg_one_mul, mul_one] at e1
  simp only [List.replicate, Nat.factorial] at e2
  rw [e0, e1, e2] at h
  have hr (g : I → ℝ) : Multiset.replicate 2 g = {g, g} := rfl
  rw [hr, hr] at h
  norm_num at h
  rw [sq]
  exact h

/-- The defect of a nonnegative source is a positive semidefinite form in the
outer window, for every boundary state. -/
theorem positive {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} (hij : i ≠ j)
    (h : Threshold.BoundaryState β ν) : Ratio.Positive i j ν := by
  intro p f hp
  have h1 := Duration.tendsto_table (i := i) (j := j) h {p, p} {f, f}
  have h2 := Duration.tendsto_table (i := i) (j := j) h {p} {f}
  have h3 := le_of_tendsto_of_tendsto' (h1.div_const 2) (h2.pow 2) fun k => by
    simpa using one_visit (u := Prod.fst) (v := torusTarget (dyadicProjection k))
      (J := fun _ => β) hij (fun _ => h.pos.le) (Duration.push_nonneg (dyadicProjection k) hp)
      (Duration.push (dyadicProjection k) f)
  rw [Ratio.defect, Duration.two, ← sq]
  linarith only [h3]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
