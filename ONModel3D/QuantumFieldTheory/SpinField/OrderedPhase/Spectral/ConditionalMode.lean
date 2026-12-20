module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ConditionalMode

/-! Transverse Fourier tests for a general real correlation. Only its
Fourier representation, symmetry at each lag and the two Hankel inequalities
enter the argument. The conditional Fourier coefficients and disintegration
are those of Critical.ConditionalMode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open Filter MeasureTheory UnitAddTorus Critical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open scoped Topology ComplexConjugate

variable {G : Site → ℝ} {ρ : ProbabilityMeasure FrequencyTorus}
  {u : Fin 2 → Site} {v : Site}

theorem Represents.frame_moment (h : Represents G ρ)
    (u : Fin 2 → Site) (v : Site) (z w : Fin 2 → ℤ) (n : ℕ) :
    (∫ q, mFourier z q.1 * conj (mFourier w q.1) * fourier (n : ℤ) q.2
      ∂(frameLaw ρ u v).toMeasure) =
      (G (n • v + (transverseSite u z - transverseSite u w)) : ℂ) := by
  have hc : Continuous (fun q : TransverseTorus × UnitAddCircle =>
      mFourier z q.1 * conj (mFourier w q.1) * fourier (n : ℤ) q.2) := by fun_prop
  rw [frameLaw,ProbabilityMeasure.toMeasure_map,integral_map
    (continuous_frequencyFrame u v).measurable.aemeasurable hc.aestronglyMeasurable,← h]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hn : (n : ℤ) • v = n • v := by ext i; simp
  simp only [frequencyFrame,mFourier_transverse,fourier_along,hn,
    sub_eq_add_neg,mFourier_add,mFourier_neg]
  ring

private theorem sum_real_of_symmetric {I : Type} [Fintype I] (a : I → I → ℝ)
    (ha : ∀ i j, a i j = a j i) (c : I → ℂ) :
    ∑ i, ∑ j, c i * conj (c j) * (a i j : ℂ) =
      (↑((∑ i, ∑ j, (c i).re * (c j).re * a i j) +
        ∑ i, ∑ j, (c i).im * (c j).im * a i j) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im,mul_zero,sub_zero,mul_neg,sub_neg_eq_add,
      add_mul,Finset.sum_add_distrib]
  · simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im,mul_zero,zero_add,mul_neg,neg_mul,add_mul,
      Finset.sum_add_distrib,Finset.sum_neg_distrib,neg_add_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ha j i,mul_comm (c j).re]

theorem Frame.weightedMode_eq (h : Frame G u v) (hρ : Represents G ρ)
    (P : C(TransverseTorus,ℂ)) {I : Type} [Fintype I] (z : I → Fin 2 → ℤ) (c : I → ℂ)
    (hp : ∀ p, P p = ∑ i, c i * mFourier (z i) p) (n : ℕ) :
    weightedMode (frameLaw ρ u v).toMeasure P n =
      (↑(layer G v (transverseSite u ∘ z) (fun i => (c i).re) n +
        layer G v (transverseSite u ∘ z) (fun i => (c i).im) n) : ℂ) := by
  let Q (i j : I) (q : TransverseTorus × UnitAddCircle) :=
    (c i * conj (c j)) * (mFourier (z i) q.1 * conj (mFourier (z j) q.1) * fourier (n:ℤ) q.2)
  have hi (i j) : Integrable (Q i j) (frameLaw ρ u v).toMeasure :=
    (by unfold Q; fun_prop : Continuous (Q i j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  let a (i j : I) := G (n • v + (transverseSite u (z i) - transverseSite u (z j)))
  refine Eq.trans ?_ (sum_real_of_symmetric a (fun i j => h.symmetry n _ _) c)
  calc
    _ = ∫ q, ∑ i, ∑ j, Q i j q ∂(frameLaw ρ u v).toMeasure := by
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only
      rw [Complex.real_smul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hp,map_sum,
        Finset.sum_mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      unfold Q
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hi i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold Q a
      rw [integral_const_mul,hρ.frame_moment]

theorem Frame.conditionalMode_hankel (h : Frame G u v) (hρ : Represents G ρ) :
    let μ := (frameLaw ρ u v).toMeasure
    ∀ᵐ q ∂μ.fst, HankelPositive (fun n => (conditionalMode μ q n).re) := by
  let μ := (frameLaw ρ u v).toMeasure
  apply hankel_ae_of_mode_tests (fun n => (integrable_conditionalMode μ n).re)
  intro P hP
  obtain ⟨I,inst,z,c,hP⟩ := modeSpan_expansion hP
  have hh : HankelPositive (fun n => (weightedMode μ P n).re) := by
    intro J hJ d b n
    simp only [μ,h.weightedMode_eq hρ P z c hP,Complex.ofReal_re,mul_add,Finset.sum_add_distrib]
    exact add_nonneg (h.hankel I z _ J d b n) (h.hankel I z _ J d b n)
  simp_rw [weightedMode_re] at hh
  exact hh

theorem Frame.conditionalMode_real (h : Frame G u v) (hρ : Represents G ρ) :
    let μ := (frameLaw ρ u v).toMeasure
    ∀ᵐ q ∂μ.fst, ∀ n, (conditionalMode μ q n).im = 0 := by
  let μ := (frameLaw ρ u v).toMeasure
  refine ae_all_iff.mpr fun n => ?_
  let H q := (conditionalMode μ q n).im
  have hi : Integrable H μ.fst := (integrable_conditionalMode μ n).im
  have hz (P) (hP : P ∈ modeSpan (Fin 2)) : (∫ q, ‖P q‖^2 * H q ∂μ.fst) = 0 := by
    obtain ⟨I,inst,z,c,hP⟩ := modeSpan_expansion hP
    refine (weightedMode_im μ P n).symm.trans ?_
    unfold μ
    rw [h.weightedMode_eq hρ P z c hP,Complex.ofReal_im]
  have hp := ae_nonneg_of_mode_tests hi fun P hP => (hz P hP).ge
  have hn : 0 ≤ᵐ[μ.fst] -H := by
    apply ae_nonneg_of_mode_tests hi.neg
    intro P hP
    simp only [Pi.neg_apply,mul_neg,integral_neg,hz P hP,neg_zero,le_refl]
  exact (hp.and hn).mono fun _ hq => le_antisymm (neg_nonneg.mp hq.2) hq.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
