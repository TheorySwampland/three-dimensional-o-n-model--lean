module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Midpoint
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The symbols of one generator form a Hermitian positive semidefinite matrix
at every nonzero momentum, bounded by the largest contact term. The averages
over a cube are quadratic forms on finite tables of the three bond directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory PhaseDiagram
open scoped ComplexConjugate ComplexOrder Topology
open Twist.IsPositive (corner card_corner)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T S : SpinSpace N →L[ℝ] SpinSpace N} {k : Momentum}

namespace Twist

private theorem hermitian_sum {X : Type*} (P : Finset X) (K : X → X → ℝ)
    (hK : ∀ x y, K x y = K y x) (u : X → ℂ) :
    ∑ x ∈ P, ∑ y ∈ P, (K x y : ℂ) * (conj (u x) * u y) =
      ((∑ x ∈ P, ∑ y ∈ P, (u x).re * (u y).re * K x y +
        ∑ x ∈ P, ∑ y ∈ P, (u x).im * (u y).im * K x y : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp only [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · rw [Complex.ofReal_im]
    simp only [Complex.im_sum]
    have h1 : ∑ x ∈ P, ∑ y ∈ P, ((K x y : ℂ) * (conj (u x) * u y)).im =
        ∑ x ∈ P, ∑ y ∈ P, K x y * ((u x).re * (u y).im) -
          ∑ x ∈ P, ∑ y ∈ P, K x y * ((u x).im * (u y).re) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.im_ofReal_mul, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [h1, Finset.sum_comm, sub_eq_zero]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hK]
    ring

private theorem sum_pairs {X : Type*} (A : Finset X) (F : X × Fin 3 → X × Fin 3 → ℂ) :
    ∑ x ∈ A ×ˢ (Finset.univ : Finset (Fin 3)), ∑ y ∈ A ×ˢ (Finset.univ : Finset (Fin 3)), F x y =
      ∑ i, ∑ j, ∑ y ∈ A, ∑ z ∈ A, F (y,i) (z,j) := by
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_product_right]
  exact Finset.sum_comm

theorem form_bounds (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (P : Finset (Site × Fin 3)) (f : Site × Fin 3 → ℝ) :
    0 ≤ ∑ x ∈ P, ∑ y ∈ P, f x * f y * twist β ν T T x.2 y.2 (y.1 - x.1) ∧
      ∑ x ∈ P, ∑ y ∈ P, f x * f y * twist β ν T T x.2 y.2 (y.1 - x.1) ≤
        β * ‖T‖^2 * ∑ x ∈ P, f x ^ 2 := by
  have he : tableForm β ν T (tableOn P f) =
      ∑ x ∈ P, ∑ y ∈ P, f x * f y * twist β ν T T x.2 y.2 (y.1 - x.1) := by
    rw [tableForm]
    have h1 (x : Site × Fin 3) (s : ℝ) : ∑ y ∈ (tableOn P f).support,
        s * tableOn P f y * twist β ν T T x.2 y.2 (y.1 - x.1) =
          ∑ y ∈ P, s * f y * twist β ν T T x.2 y.2 (y.1 - x.1) :=
      sum_tableOn P f (fun y t => s * t * twist β ν T T x.2 y.2 (y.1 - x.1)) (fun y => by ring)
    simp only [h1]
    exact sum_tableOn P f (fun x s => ∑ y ∈ P, s * f y * twist β ν T T x.2 y.2 (y.1 - x.1))
      (fun x => Finset.sum_eq_zero fun y _ => by ring)
  rw [← he]
  refine ⟨tableForm_nonneg hβ hν hT _, ?_⟩
  rw [tableForm_eq hν.stationary]
  refine (sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)).trans ?_
  rw [sum_tableOn P f (fun x s => s^2 * Ward.contact β ν T T x.2) (fun x => by ring), Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_comm (β * _)]
  exact mul_le_mul_of_nonneg_left (contact_le hβ.le T x.2) (sq_nonneg _)

/-- The averaged matrix is a real quadratic form between zero and the contact bound. -/
theorem average_form (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (w : Fin 3 → ℂ) (n : ℕ)
    (k : Momentum) : ∃ q : ℝ, 0 ≤ q ∧ q ≤ β * ‖T‖^2 * ∑ j, ‖w j‖^2 ∧
      ∑ i, ∑ j, conj (w i) * w j *
        (conj (half i k) * half j k * transform (twist β ν T T i j) (fejer n) k) = q := by
  let P := corner (n+1) ×ˢ (Finset.univ : Finset (Fin 3))
  let u (x : Site × Fin 3) : ℂ := w x.2 * half x.2 k * wave k x.1
  let K (x y : Site × Fin 3) := twist β ν T T x.2 y.2 (y.1 - x.1)
  have hK (x y) : K x y = K y x := by
    change twist β ν T T x.2 y.2 (y.1 - x.1) = twist β ν T T y.2 x.2 (x.1 - y.1)
    rw [Ward.twist_swap hν.stationary, neg_sub]
  have hn : (0:ℝ) < (n+1)^3 := by positivity
  have hn' : ((n+1 : ℝ) : ℂ)^3 ≠ 0 := by exact_mod_cast hn.ne'
  have hu (x : Site × Fin 3) : (u x).re^2 + (u x).im^2 = ‖w x.2‖^2 := by
    have h1 : ‖u x‖ = ‖w x.2‖ := by simp [u]
    rw [← h1, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hs : ∑ x ∈ P, ‖w x.2‖^2 = (n+1)^3 * ∑ j, ‖w j‖^2 := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul, card_corner]
    push_cast
    rfl
  obtain ⟨a1,a2⟩ := form_bounds hβ hν hT P fun x => (u x).re
  obtain ⟨b1,b2⟩ := form_bounds hβ hν hT P fun x => (u x).im
  let r := ∑ x ∈ P, ∑ y ∈ P, (u x).re * (u y).re * K x y +
    ∑ x ∈ P, ∑ y ∈ P, (u x).im * (u y).im * K x y
  have hr : r ≤ β * ‖T‖^2 * ((n+1)^3 * ∑ j, ‖w j‖^2) := by
    refine (add_le_add a2 b2).trans_eq ?_
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => hu x, hs]
  have he : ((n+1 : ℝ) : ℂ)^3 * ∑ i, ∑ j, conj (w i) * w j *
      (conj (half i k) * half j k * transform (twist β ν T T i j) (fejer n) k) = r := by
    rw [← hermitian_sum P K hK u, sum_pairs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      _ = conj (w i) * w j * (conj (half i k) * half j k) *
          (((n+1 : ℝ) : ℂ)^3 * transform (twist β ν T T i j) (fejer n) k) := by ring
      _ = _ := by
        rw [transform_corner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [u, K, map_mul]
        ring
  refine ⟨r / (n+1)^3, div_nonneg (add_nonneg a1 b1) hn.le, ?_, ?_⟩
  · rw [div_le_iff₀ hn]
    refine hr.trans_eq ?_
    ring
  · refine mul_left_cancel₀ hn' (he.trans ?_)
    push_cast at hn' ⊢
    rw [mul_div_cancel₀ _ hn']

end Twist

/-- The matrix of twist symbols of two generators. -/
def twistMatrix (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T S : SpinSpace N →L[ℝ] SpinSpace N) (k : Momentum) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => twistSymbol β ν T S i j k

/-- Exchanging the generators conjugates and transposes the symbols. -/
theorem twistSymbol_conj (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (hS : S.adjoint = -S)
    (hk : k ∈ zone) (h0 : k ≠ 0) (i j : Fin 3) :
    conj (twistSymbol β ν S T j i k) = twistSymbol β ν T S i j k := by
  refine tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp
    (Twist.tendsto_twist hβ hν hS hT hk h0 j i)) ((Twist.tendsto_twist hβ hν hT hS hk h0 i j).congr
      fun n => ?_)
  have h : conj (Twist.transform (twist β ν S T j i) (Twist.fejer n) k) =
      Twist.transform (twist β ν T S i j) (Twist.fejer n) k := by
    rw [Twist.transform, Twist.transform, Complex.conj_tsum, ← (Equiv.neg Site).tsum_eq]
    refine tsum_congr fun x => ?_
    rw [map_mul, Complex.conj_ofReal, Equiv.neg_apply, Twist.fejer_neg, Twist.wave_neg,
      Complex.conj_conj, ← Ward.twist_swap hν.stationary]
  simp only [Function.comp_apply, map_mul, Complex.conj_conj, h]
  ring

/-- The quadratic form of one generator is real, nonnegative and bounded. -/
theorem twistSymbol_form (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (hk : k ∈ zone)
    (h0 : k ≠ 0) (w : Fin 3 → ℂ) : ∃ q : ℝ, 0 ≤ q ∧ q ≤ β * ‖T‖^2 * ∑ j, ‖w j‖^2 ∧
      ∑ i, ∑ j, conj (w i) * w j * twistSymbol β ν T T i j k = q := by
  choose q h1 h2 h3 using fun n => Twist.average_form hβ hν hT w n k
  have ht : Tendsto (fun n => (q n : ℂ)) atTop
      (𝓝 (∑ i, ∑ j, conj (w i) * w j * twistSymbol β ν T T i j k)) := by
    simp only [← h3]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (Twist.tendsto_twist hβ hν hT hT hk h0 i j).const_mul _
  have hr : Tendsto q atTop (𝓝 (∑ i, ∑ j, conj (w i) * w j * twistSymbol β ν T T i j k).re) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp ht
  refine ⟨_, ge_of_tendsto' hr h1, le_of_tendsto' hr h2, ?_⟩
  exact tendsto_nhds_unique ht ((Complex.continuous_ofReal.tendsto _).comp hr)

theorem twistMatrix_isHermitian (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hk : k ∈ zone) (h0 : k ≠ 0) : (twistMatrix β ν T T k).IsHermitian := by
  ext i j
  exact twistSymbol_conj hβ hν hT hT hk h0 i j

private theorem dot_twistMatrix (w : Fin 3 → ℂ) : star w ⬝ᵥ (twistMatrix β ν T T k).mulVec w =
    ∑ i, ∑ j, conj (w i) * w j * twistSymbol β ν T T i j k := by
  simp only [dotProduct, Matrix.mulVec, twistMatrix, Matrix.of_apply, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def]
  ring

theorem twistMatrix_posSemidef (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hk : k ∈ zone) (h0 : k ≠ 0) : (twistMatrix β ν T T k).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨twistMatrix_isHermitian hβ hν hT hk h0, fun w => ?_⟩
  obtain ⟨q,hq,_,he⟩ := twistSymbol_form hβ hν hT hk h0 w
  rw [dot_twistMatrix, he]
  exact Complex.zero_le_real.mpr hq

/-- The symbols of one generator are bounded by the scalar `β * ‖T‖^2`. -/
theorem twistMatrix_le (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hk : k ∈ zone) (h0 : k ≠ 0) :
    (((β * ‖T‖^2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - twistMatrix β ν T T k).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun w => ?_⟩
  · refine Matrix.IsHermitian.sub ?_ (twistMatrix_isHermitian hβ hν hT hk h0)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
  obtain ⟨q,_,hq,he⟩ := twistSymbol_form hβ hν hT hk h0 w
  have h1 : star w ⬝ᵥ w = ((∑ j, ‖w j‖^2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    dot_twistMatrix, he, h1, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr hq)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
