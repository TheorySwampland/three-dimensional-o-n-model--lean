module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ReflectedNull
public import NonzeroQFT.HankelMirrorVolume
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.HarmonicReflection
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift

/-! Reflection positivity of the limiting two-point form. Symmetry of
the real mixed terms cancels the imaginary part for complex weights.
The three lattice identifications follow Critical.Rotation.Mirrors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open Filter MeasureTheory QFTInfra.Foundation
open Critical (RealTest HasCubicSymmetry)
open QFTInfra.LatticeMaximalCorrelation
  (IsReflectionPositiveState ReflectionPositive axisReflection diagonalReflection)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
    reflectSite diagonalSite negativeDiagonalSite negativeDiagonalSite_apply)
open scoped ComplexOrder

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N}
  {v : SpinSpace N} {R : ℕ → Scale}

private theorem complex_sum_nonneg {I : Type} [Fintype I] (K : I → I → ℝ)
    (hp : ∀ a : I → ℝ, 0 ≤ ∑ i, ∑ j, a i * a j * K i j)
    (hs : ∀ a d : I → ℝ, (∑ i, ∑ j, a i * d j * K i j) =
      ∑ i, ∑ j, d i * a j * K i j) (c : I → ℂ) :
    0 ≤ ∑ i, ∑ j, star (c i) * c j * (K i j : ℂ) := by
  apply Complex.nonneg_iff.mpr
  constructor
  · simp only [Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, mul_zero, sub_zero, neg_mul,
      sub_neg_eq_add, add_mul, Finset.sum_add_distrib]
    exact add_nonneg (hp (fun i => (c i).re)) (hp (fun i => (c i).im))
  · simp only [Complex.im_sum, Complex.mul_im, Complex.star_def, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, mul_zero, zero_add, neg_mul,
      add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hs (fun i => (c i).re) (fun i => (c i).im), add_neg_cancel]

/-- The positive side is strict. The grid test vanishes even at sites on the mirror. -/
theorem mirrorPositive_of_limit (m : FieldMirror)
    (hr : ReflectionPositive ν.toMeasure {x | 0 < m.height x} m.site)
    (hm : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ m.site) ν.toMeasure ν.toMeasure)
    (hl : HasFieldLimit atTop (fun k => ν.map (fluctuation v (R k))) μ)
    (b : SpinSpace N) : MirrorPositive (fieldPair μ b) m := by
  intro I _ c f hf hF
  let F (i : I) (_ : Fin 1) := directionTest b (f i)
  let G (i : I) (_ : Fin 1) := directionTest b (m.reflectTest (f i))
  have hG (i : I) (j : Fin 1) (y : Point 2) : G i j y = F i j (m.reflect y) := rfl
  have hs (r : Scale) (x : Site) : samplePoint r (m.site x) = m.reflect (samplePoint r x) := by
    rw [samplePoint_eq_latticePoint, samplePoint_eq_latticePoint, m.reflect_grid]
  have he (a d : I → ℝ) :
      (∑ i, ∑ j, a i * d j * fieldPair μ b (m.reflectTest (f i)) (f j)) =
        ∫ ω, fieldPolynomial a G ω * fieldPolynomial d F ω ∂μ.toMeasure := by
    rw [integral_fieldPolynomial_mul (μ := μ) (fun k u => (hl.2 k u).1)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [mixedMoment, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
      Fin.prod_univ_one, F, G, fieldPair]
  have hsym (a d : I → ℝ) := integral_reflectedPolynomial_symm hm m.reflect_involutive hs hl
    a F G d F G hG hG
  refine complex_sum_nonneg (fun i j => fieldPair μ b (m.reflectTest (f i)) (f j)) ?_ ?_ c
  · intro a
    rw [he, ← hsym]
    refine integral_reflectedPolynomial_nonneg hr m.reflect_involutive hs hl a F G
      (fun i _ => hasCompactSupport_directionTest b (hf i)) (.of_forall fun k i _ x hx => ?_) hG
    have hx' : m.height x ≤ 0 := le_of_not_gt hx
    have hx'' : m.level (samplePoint (R k) x) ≤ 0 := by
      rw [samplePoint_eq_latticePoint, m.level_grid]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (R k).property.le) (by exact_mod_cast hx')
    change directionTest b (f i) (samplePoint (R k) x) = 0
    rw [directionTest_apply, hF i _ hx'', zero_smul]
  · intro a d
    rw [he, he, ← hsym a d]
    apply integral_congr_ae
    filter_upwards with ω
    exact mul_comm _ _

private theorem mirrorPositive_of_reflection {m : FieldMirror} {T : Site → Site} {S : Set Site}
    (he : ⇑m.site = T) (hh : ∀ x, 0 < m.height x → x ∈ S)
    (hm : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ T) ν.toMeasure ν.toMeasure)
    (hp : ReflectionPositive ν.toMeasure S T)
    (hl : HasFieldLimit atTop (fun k => ν.map (fluctuation v (R k))) μ)
    (b : SpinSpace N) : MirrorPositive (fieldPair μ b) m := by
  refine mirrorPositive_of_limit m ?_ ?_ hl b
  · rw [he]
    exact fun A hA hsub => hp A hA fun x hx => hh x (hsub hx)
  · rwa [he]

variable (hr : IsReflectionPositiveState ν.toMeasure)
  (hl : HasFieldLimit atTop (fun k => ν.map (fluctuation v (R k))) μ) (b : SpinSpace N)

include hr hl in
theorem mirrorPositive_axis (i : Fin 3) :
    MirrorPositive (fieldPair μ b) (coordinateFieldMirror i) := by
  refine mirrorPositive_of_reflection ?_ ?_
    (HasCubicSymmetry.axis hr.cubic hr.stationary i 0) (hr.axis i 0) hl b
  · change ⇑(reflectSite i) = axisReflection i 0
    funext x
    simp [axisReflection, reflectSite]
  · intro x hx
    change 0 < x i at hx
    change 0 ≤ 2 * x i
    omega

include hr hl in
theorem mirrorPositive_diagonal (i j : Fin 3) (hij : i ≠ j) :
    MirrorPositive (fieldPair μ b) (diagonalFieldMirror i j hij) := by
  refine mirrorPositive_of_reflection ?_ ?_
    (HasCubicSymmetry.diagonal hr.cubic hr.stationary i j hij (-1) (.inr rfl) 0)
    (hr.diagonal i j hij (-1) (.inr rfl) 0) hl b
  · change ⇑(diagonalSite i j) = diagonalReflection i j (-1) 0
    funext x k
    by_cases hi : k = i
    · subst k
      simp [diagonalSite, diagonalReflection]
    by_cases hj : k = j
    · subst k
      simp [diagonalSite, diagonalReflection, hi]
    simp [diagonalSite, diagonalReflection, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  · intro x hx
    change 0 < x i - x j at hx
    change 0 ≤ x i + -1 * x j
    omega

include hr hl in
theorem mirrorPositive_negativeDiagonal (i j : Fin 3) (hij : i ≠ j) :
    MirrorPositive (fieldPair μ b) (negativeDiagonalFieldMirror i j hij) := by
  refine mirrorPositive_of_reflection ?_ ?_
    (HasCubicSymmetry.diagonal hr.cubic hr.stationary i j hij 1 (.inl rfl) 0)
    (hr.diagonal i j hij 1 (.inl rfl) 0) hl b
  · change ⇑(negativeDiagonalSite i j) = diagonalReflection i j 1 0
    funext x k
    simp [negativeDiagonalSite_apply i j hij, diagonalReflection]
  · intro x hx
    change 0 < x i + x j at hx
    change 0 ≤ x i + 1 * x j
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
