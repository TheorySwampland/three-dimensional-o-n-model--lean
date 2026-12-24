module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Leg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The zero-free strip of a graph with turned field legs. The sources stay in
the tube over the open light cone as long as every real angle is less than a
quarter turn and every site carries a leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)
open FixedCenter (poleSpin poleSpin_apply)
open scoped InnerProductSpace

variable {I E K : Type} [Fintype I] [Fintype E] [Fintype K] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {κ : K → I} {g d : K → ℝ}


/-- The inner product splits into the axial and the transverse part. -/
theorem inner_split (e s t : Spin N) : ⟪s.val, t.val⟫_ℝ = axial e s * axial e t +
    ⟪lateral e s, lateral e t⟫_ℝ := by
  have h := (transverse e).inner_orthogonalProjectionOnto_eq_of_mem_left (lateral e s) t.val
  have h1 : (lateral e s : SpinSpace N) = s.val - ⟪e.val, s.val⟫_ℝ • e.val := by
    have h2 := (ℝ ∙ e.val).starProjection_orthogonal_val s.val
    rw [Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere e)] at h2
    exact h2
  have h3 : ⟪lateral e s, lateral e t⟫_ℝ = ⟪(lateral e s : SpinSpace N), t.val⟫_ℝ := by
    rw [Submodule.coe_inner]
    exact h
  rw [h3, h1, inner_sub_left, real_inner_smul_left, axial, axial]
  ring

theorem norm_side (hij : i ≠ j) : ‖side hij‖ = 1 := by
  change ‖(EuclideanSpace.single j (1:ℝ) : SpinSpace N)‖ = 1
  simp

/-- The zero-free region without any condition on the edges. -/
theorem partition_ne_zero_cone {V F : Type} [Fintype V] [Fintype F] (a b : F → V) (e : Spin N)
    {J : F → ℝ} {L : F → transverse e →L[ℝ] transverse e} {A : V → transverse e →L[ℝ] transverse e}
    (hJ : ∀ b, ‖L b‖ ≤ J b) (hA : ∀ x, (A x).IsPositive) {h : V → ℂ} {p q : V → transverse e}
    (hcone : ∀ x, ‖q x‖ < (h x).re) : partitionFunction a b e J L A h p q ≠ 0 := by
  let c : Fin N := ⟨0, N.pos⟩
  have hw : ‖(EuclideanSpace.single c 1 : SpinSpace N)‖ = ‖e.val‖ := by
    simp [norm_eq_of_mem_sphere e]
  have hU := Submodule.reflection_sub hw
  rw [partitionFunction_rotate hU]
  exact (admits_real hU a b hJ hA p).ne_zero (source_mem_future hU hcone) (beam_none _ _)

/-- The partition function has no zeros while all real angles are below a quarter turn. -/
theorem legValue_ne_zero (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)
    (hg : ∀ k, 0 ≤ g k) (hs : ∀ x, ∃ k, κ k = x ∧ 0 < g k)
    {z : ℂ} (hz : ∀ k, |z.re * d k| < Real.pi / 2) :
    legValue (N := N) i j u v J κ g d z ≠ 0 := by
  classical
  let c (x : I) : ℂ := ∑ k with κ k = x, (g k : ℂ) * Complex.cos (z * d k)
  let s (x : I) : ℂ := -∑ k with κ k = x, (g k : ℂ) * Complex.sin (z * d k)
  have hcos (k : K) : 0 < Real.cos (z.re * d k) :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp (hz k)).1, (abs_lt.mp (hz k)).2⟩
  have hzk (k : K) : z * d k = ((z.re * d k : ℝ) : ℂ) + ((z.im * d k : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast
    ring
  have hre (k : K) : (Complex.cos (z * d k)).re =
      Real.cos (z.re * d k) * Real.cosh (z.im * d k) := by
    rw [hzk, Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him (k : K) : (Complex.sin (z * d k)).im =
      Real.cos (z.re * d k) * Real.sinh (z.im * d k) := by
    rw [hzk, Complex.sin_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
    simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hlt (k : K) : |Real.sinh (z.im * d k)| < Real.cosh (z.im * d k) := by
    rw [abs_lt]
    constructor
    · have := Real.exp_pos (z.im * d k)
      rw [← Real.cosh_add_sinh] at this
      linarith only [this]
    · have := Real.exp_pos (-(z.im * d k))
      rw [← Real.cosh_sub_sinh] at this
      linarith only [this]
  have h := partition_ne_zero_cone u v (poleSpin i) (J := J)
    (L := fun e => J e • ContinuousLinearMap.id ℝ _) (A := fun _ => 0) (fun e => ContinuousLinearMap.opNorm_le_bound _ (hJ e) fun y => by
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hJ e)])
    (fun _ => ContinuousLinearMap.isPositive_zero) (h := c) (p := fun x => (s x).re • side hij)
    (q := fun x => (s x).im • side hij) (fun x => ?_)
  · have he : partitionFunction u v (poleSpin i) J (fun e => J e • ContinuousLinearMap.id ℝ _)
        (fun _ => 0) c (fun x => (s x).re • side hij) (fun x => (s x).im • side hij) =
          legValue i j u v J κ g d z := by
      refine integral_congr_ae (ae_of_all _ fun σ => congrArg Complex.exp ?_)
      have hx (x : I) : ⟪(poleSpin i).val, (σ x).val⟫_ℝ = (σ x).val i :=
        PhaseDiagram.Length.inner_pole i _
      have h1 : ∑ b, (J b * axial (poleSpin i) (σ (u b)) * axial (poleSpin i) (σ (v b)) +
          ⟪lateral (poleSpin i) (σ (u b)), (J b • ContinuousLinearMap.id ℝ _)
            (lateral (poleSpin i) (σ (v b)))⟫_ℝ) = exchange u v J σ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [inner_split (poleSpin i), smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
        ring
      have h2 (x : I) : c x * ((σ x).val i : ℂ) + (((s x).re * (σ x).val j : ℝ) : ℂ) +
          Complex.I * (((s x).im * (σ x).val j : ℝ) : ℂ) =
            ∑ k with κ k = x, (g k : ℂ) * (Complex.cos (z * d k) * ((σ x).val i : ℂ) -
              Complex.sin (z * d k) * ((σ x).val j : ℂ)) := by
        have h3 : (((s x).re * (σ x).val j : ℝ) : ℂ) + Complex.I * (((s x).im * (σ x).val j : ℝ) : ℂ) =
            s x * ((σ x).val j : ℂ) := by
          conv_rhs => rw [← Complex.re_add_im (s x)]
          push_cast
          ring
        rw [add_assoc, h3]
        simp only [c, s, neg_mul, Finset.sum_mul]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      dsimp only
      rw [legAction, sum_leg fun k x => (g k : ℂ) * (Complex.cos (z * d k) * ((σ x).val i : ℂ) -
        Complex.sin (z * d k) * ((σ x).val j : ℂ))]
      refine congrArg₂ (· + ·) (congrArg _ h1) (Finset.sum_congr rfl fun x _ => ?_)
      rw [← h2]
      simp only [real_inner_smul_left, inner_side, hx, zero_apply, inner_zero_right,
        Complex.ofReal_zero, sub_zero]
    rwa [he] at h
  · rw [norm_smul, norm_side, mul_one, Real.norm_eq_abs]
    have h4 : (s x).im = -∑ k with κ k = x, g k * (Real.cos (z.re * d k) * Real.sinh (z.im * d k)) := by
      simp only [s, Complex.neg_im, Complex.im_sum, Complex.im_ofReal_mul, him]
    have h5 : (c x).re = ∑ k with κ k = x, g k * (Real.cos (z.re * d k) * Real.cosh (z.im * d k)) := by
      simp only [c, Complex.re_sum, Complex.re_ofReal_mul, hre]
    rw [h4, h5, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    have h6 (k : K) : |g k * (Real.cos (z.re * d k) * Real.sinh (z.im * d k))| =
        g k * (Real.cos (z.re * d k) * |Real.sinh (z.im * d k)|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hg k), abs_of_pos (hcos k)]
    simp only [h6]
    obtain ⟨k, hk, hk0⟩ := hs x
    refine Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hlt k).le (hcos k).le) (hg k)) ⟨k, by simp [hk], ?_⟩
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hlt k) (hcos k)) hk0

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
