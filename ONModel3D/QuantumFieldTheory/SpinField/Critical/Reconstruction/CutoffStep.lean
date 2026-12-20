module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.PointError
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.DyadicTail

/-! Real and complex bounds for the same finite cutoff chain at
spectral scale q. This is the product (4) with radius squared B q. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain

open Rotation OSReconstruction Real
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)

variable {N : ℕ+} {M : MomentFamily N} {K : Rotation.Kernel N}
  {h : Reflected M (coordinateFieldMirror 0)} {V : PointFamily h K}
  (A : TimeCutoff V) {k : ℕ} {t q : ℝ}

def radius (t q : ℝ) := sqrt (A.B t) * sqrt q

theorem radius_nonneg (t q : ℝ) : 0 ≤ radius A t q := by unfold radius; positivity

theorem radius_mono (t : ℝ) : Monotone (radius A t) :=
  fun _ _ hq => mul_le_mul_of_nonneg_left (sqrt_monotone hq) (sqrt_nonneg _)

theorem B_pos (ht : 0 < t) : 0 < A.B t := by
  have hc := zero_lt_one.trans_le A.one_le_C
  rw [A.B_eq]
  positivity

theorem radius_sq (ht : 0 < t) (hq : 1 ≤ q) :
    radius A t q ^ 2 = A.B t * q := by
  rw [radius,mul_pow,sq_sqrt (B_pos A ht).le,sq_sqrt (zero_le_one.trans hq)]

def cutoff (t : ℝ) (l : Fin (k+1) → Fin N) (q : ℝ) (z : Fin k → ℂ)
    (y : Section43SpatialSpace 2 k) : ℂ :=
  product A t (radius A t q) k l z (planes k y)

theorem cutoff_continuous (t : ℝ) (l : Fin (k+1) → Fin N) (q : ℝ) :
    ContinuousOn (fun p : (Fin k → ℂ) × Section43SpatialSpace 2 k => cutoff A t l q p.1 p.2)
      (region k t ×ˢ Set.univ) := by
  let F (p : (Fin k → ℂ) × Section43SpatialSpace 2 k) := (p.1,planes k p.2)
  have hc : Continuous F :=
    continuous_fst.prodMk ((continuous_planes k).comp continuous_snd)
  have hm : Set.MapsTo F (region k t ×ˢ Set.univ) (region k t ×ˢ Set.univ) :=
    fun _ hp => ⟨hp.1,Set.mem_univ _⟩
  unfold cutoff
  simpa only [Function.comp_def,F] using
    (product_continuous A t (radius A t q) k l).comp hc.continuousOn hm

theorem cutoff_holomorphic (t : ℝ) (l : Fin (k+1) → Fin N) (q : ℝ)
    (y : Section43SpatialSpace 2 k) :
    DifferentiableOn ℂ (fun z => cutoff A t l q z y) (region k t) :=
  product_holomorphic A t (radius A t q) k l _

theorem cutoff_bound (ht : 0 < t) (l : Fin (k+1) → Fin N) (q : ℝ)
    {z : Fin k → ℂ} (hz : z ∈ region k t) (y : Section43SpatialSpace 2 k) :
    ‖cutoff A t l q z y‖ ≤ radius A t q ^ (k+1) :=
  product_bound A t _ ht (radius_nonneg A t q) k l z _ hz

theorem cutoff_error (hd : ChartDensity M K) (ht : 0 < t) (l : Fin (k+1) → Fin N)
    (hq : 1 ≤ q) (hb : A.q₀ * log (exp 1 + k) ≤ q)
    {τ : Fin k → ℝ} (hτ : ∀ j, t < τ j) (y : Section43SpatialSpace 2 k) :
    ‖cutoff A t l q (fun j => τ j) y - realValue K l τ y‖ ≤
      (k + 1 : ℝ) * radius A t q ^ (k+1) * exp (-(A.c * exp (q/16))) := by
  have hp := B_pos A ht
  have hr : sqrt (A.B t) ≤ radius A t q :=
    le_mul_of_one_le_right (sqrt_nonneg _) (one_le_sqrt.mpr hq)
  have he := product_error A hd ht (radius_nonneg A t q) hr l hτ y
    (by rw [radius_sq A ht hq, mul_div_cancel_left₀ _ hp.ne']; exact hb)
  rw [tailRate,radius_sq A ht hq,show A.B t * q / (16 * A.B t) = q/16 by field_simp,
    neg_mul] at he
  exact he

/-- Both the norm estimate and the real-axis error may use this
common factor for the two adjacent scales q and 2q. -/
def weight (t : ℝ) (s : ℕ) (q : ℝ) := 2 * (s:ℝ) * radius A t (2*q) ^ s

theorem weight_nonneg (t : ℝ) (s : ℕ) (q : ℝ) : 0 ≤ weight A t s q := by
  have := radius_nonneg A t (2*q)
  unfold weight
  positivity

theorem cutoff_sub_bound (ht : 0 < t) (l : Fin (k+1) → Fin N) (hq : 1 ≤ q)
    {z : Fin k → ℂ} (hz : z ∈ region k t) (y : Section43SpatialSpace 2 k) :
    ‖cutoff A t l (2*q) z y - cutoff A t l q z y‖ ≤ weight A t (k+1) q := by
  have hr := pow_le_pow_left₀ (radius_nonneg A t q)
    (radius_mono A t (by linarith : q ≤ 2*q)) (k+1)
  refine (norm_sub_le _ _).trans ((add_le_add (cutoff_bound A ht l _ hz y)
    ((cutoff_bound A ht l _ hz y).trans hr)).trans ?_)
  rw [← two_mul,weight,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k])
    (pow_nonneg (radius_nonneg A _ _) _)

theorem cutoff_sub_error (hd : ChartDensity M K) (ht : 0 < t) (l : Fin (k+1) → Fin N)
    (hq : 1 ≤ q) (hb : A.q₀ * log (exp 1 + k) ≤ q)
    {τ : Fin k → ℝ} (hτ : ∀ j, t < τ j) (y : Section43SpatialSpace 2 k) :
    ‖cutoff A t l (2*q) (fun j => τ j) y - cutoff A t l q (fun j => τ j) y‖ ≤
      weight A t (k+1) q * exp (-(A.c * exp (q/16))) := by
  have hq' : q ≤ 2*q := by linarith
  have h₁ := cutoff_error A hd ht l (hq.trans hq') (hb.trans hq') hτ y
  have h₂ := cutoff_error A hd ht l hq hb hτ y
  have hr := pow_le_pow_left₀ (radius_nonneg A t q) (radius_mono A t hq') (k+1)
  have hx : exp (-(A.c * exp (2*q/16))) ≤ exp (-(A.c * exp (q/16))) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith)) A.c_pos.le))
  have hn := radius_nonneg A t (2*q)
  rw [← sub_sub_sub_cancel_right _ _ (realValue K l τ y)]
  refine (norm_sub_le _ _).trans ((add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_left hx (by positivity)))
    (h₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)))).trans_eq ?_)
  unfold weight
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
end
