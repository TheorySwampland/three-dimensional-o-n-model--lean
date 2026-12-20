module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.FrameReflection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ModeTest

/-! A complex transverse polynomial gives two real Hankel sequences.
The mixed imaginary terms cancel by symmetry of each lag matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory UnitAddTorus StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open scoped ComplexConjugate

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus} {u : Fin 2 → Site} {v : Site}
  {I : Type} [Fintype I]

private theorem pair_sum_real (c : I → ℂ) (A : I → I → ℝ)
    (ha : ∀ i j, A i j = A j i) :
    (∑ i, ∑ j, (c i * conj (c j)) * (A i j : ℂ)) =
    (↑((∑ i, ∑ j, (c i).re * (c j).re * A i j) +
       (∑ i, ∑ j, (c i).im * (c j).im * A i j) : ℝ) : ℂ) := by
  have he : ∀ i j, conj (c i) * c j * (A i j : ℂ) = c j * conj (c i) * (A j i : ℂ) := by
    intro i j
    rw [ha i j,mul_comm (conj _)]
  let Z := ∑ i, ∑ j, (c i * conj (c j)) * (A i j : ℂ)
  have hr : conj Z = Z := by
    simp only [Z,map_sum,map_mul,starRingEnd_self_apply,Complex.conj_ofReal,he]
    exact Finset.sum_comm
  refine (Complex.conj_eq_iff_re.mp hr).symm.trans ?_
  simp only [Z,Complex.re_sum,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_neg,sub_neg_eq_add,add_mul,
    Finset.sum_add_distrib]

def weightedMode (μ : Measure (TransverseTorus × UnitAddCircle))
    (P : C(TransverseTorus,ℂ)) (n : ℕ) : ℂ :=
  ∫ q, ‖P q.1‖^2 • fourier (n:ℤ) q.2 ∂μ

theorem FrameReflection.weightedMode_eq (h : FrameReflection ν u v)
    (hρ : RepresentsSpinCorrelation ν ρ) (P : C(TransverseTorus,ℂ))
    (z : I → Fin 2 → ℤ) (c : I → ℂ)
    (hp : ∀ p, P p = ∑ i, c i * mFourier (z i) p) (n : ℕ) :
    weightedMode (frameLaw ρ u v).toMeasure P n =
      (↑(layerCorrelation ν v (transverseSite u ∘ z) (fun i => (c i).re) n +
        layerCorrelation ν v (transverseSite u ∘ z) (fun i => (c i).im) n) : ℂ) := by
  let Q (i j : I) (q : TransverseTorus × UnitAddCircle) :=
    (c i * conj (c j)) * (mFourier (z i) q.1 * conj (mFourier (z j) q.1) * fourier (n:ℤ) q.2)
  have hi (i j) : Integrable (Q i j) (frameLaw ρ u v).toMeasure :=
    (by unfold Q; fun_prop : Continuous (Q i j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (q : TransverseTorus × UnitAddCircle) :
      ‖P q.1‖^2 • fourier (n:ℤ) q.2 = ∑ i, ∑ j, Q i j q := by
    rw [Complex.real_smul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hp,map_sum,
      Finset.sum_mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    unfold Q
    ring
  let A (i j : I) := spinTwoPoint ν (n • v + (transverseSite u (z i) - transverseSite u (z j)))
  apply Eq.trans _ (pair_sum_real c A (fun i j => h.symmetry n _ _))
  rw [weightedMode]
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold Q A
  rw [integral_const_mul,hρ.frame_moment]

theorem FrameReflection.weightedMode_real (h : FrameReflection ν u v)
    (hρ : RepresentsSpinCorrelation ν ρ) (P : C(TransverseTorus,ℂ)) (hp : P ∈ modeSpan (Fin 2))
    (n : ℕ) : (weightedMode (frameLaw ρ u v).toMeasure P n).im = 0 := by
  obtain ⟨I,inst,z,c,hP⟩ := modeSpan_expansion hp
  rw [h.weightedMode_eq hρ P z c hP,Complex.ofReal_im]

theorem FrameReflection.weightedMode_hankel (h : FrameReflection ν u v)
    (hρ : RepresentsSpinCorrelation ν ρ) (P : C(TransverseTorus,ℂ)) (hp : P ∈ modeSpan (Fin 2)) :
    HankelPositive (fun n => (weightedMode (frameLaw ρ u v).toMeasure P n).re) := by
  obtain ⟨I,inst,z,c,hP⟩ := modeSpan_expansion hp
  intro J hJ d b n
  simp only [h.weightedMode_eq hρ P z c hP,Complex.ofReal_re,mul_add,Finset.sum_add_distrib]
  exact add_nonneg (h.hankel I z _ J d b n) (h.hankel I z _ J d b n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
