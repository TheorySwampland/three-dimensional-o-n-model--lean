module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Exponential

/-!
# The partition function in a planar field

A general planar field is split into four signals with nonnegative
weights. This bounds its partition function by the free one, at all
radii of the graph at the same time.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (mean prior)
open NonGaussian.Bridge (vacuum)
open NonGaussian.Bridge.Prediction (coord density density_cont density_pos integral_density)
open NonGaussian.Bridge.Chain (variance variance_nonneg family family_mono)
open NonGaussian.Bridge.Chain.Projection (profile moments power_le coeff_eq)
open NonGaussian.Bridge.Chain.Lattice (variance_window variance_smul)
open scoped Topology InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] (g : NonGaussian.Bridge.Graph I E)
  {q w : I → ℝ}

variable [DecidableEq I]

/-- A planar field with the radii of the graph. -/
def field (h : I → Fin 2 → ℝ) (q : I → ℝ) (σ : I → Spin 2) : ℝ :=
  ∑ i, Real.sqrt (q i) * ∑ c, h i c * coord c i σ

/-- The absolute field at one site. -/
def size (h : I → Fin 2 → ℝ) (i : I) : ℝ := ∑ c, |h i c|

omit [Fintype I] [DecidableEq I] in
theorem size_nonneg (h : I → Fin 2 → ℝ) : 0 ≤ size h :=
  fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem exp_four (a b c d : ℝ) : Real.exp (a - b + c - d) ≤
    1 / 2 * (Real.cosh (4 * a) + Real.cosh (4 * b) + Real.cosh (4 * c) + Real.cosh (4 * d)) := by
  have hm (x y : ℝ) : Real.exp ((x + y) / 2) ≤ (Real.exp x + Real.exp y) / 2 := by
    have h := sq_nonneg (Real.exp (x / 2) - Real.exp (y / 2))
    have h₁ : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have h₂ : Real.exp (y / 2) ^ 2 = Real.exp y := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have h₃ : Real.exp (x / 2) * Real.exp (y / 2) = Real.exp ((x + y) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  have h₁ := hm (2 * (a - b)) (2 * (c - d))
  have h₂ := hm (4 * a) (-(4 * b))
  have h₃ := hm (4 * c) (-(4 * d))
  have hc (x : ℝ) : Real.exp x ≤ 2 * Real.cosh x := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-x)]
  have h₄ := hc (4 * a)
  have h₅ := hc (-(4 * b))
  have h₆ := hc (4 * c)
  have h₇ := hc (-(4 * d))
  rw [Real.cosh_neg] at h₅ h₇
  rw [show (2 * (a - b) + 2 * (c - d)) / 2 = a - b + c - d by ring] at h₁
  rw [show (4 * a + -(4 * b)) / 2 = 2 * (a - b) by ring] at h₂
  rw [show (4 * c + -(4 * d)) / 2 = 2 * (c - d) by ring] at h₃
  linarith

omit [DecidableEq I] in
private theorem field_split (h : I → Fin 2 → ℝ) (q : I → ℝ) (σ : I → Spin 2) :
    field h q σ = signal (profile (fun i => max (h i 0) 0) q) 0 σ -
      signal (profile (fun i => max (-h i 0) 0) q) 0 σ +
      signal (profile (fun i => max (h i 1) 0) q) 1 σ -
      signal (profile (fun i => max (-h i 1) 0) q) 1 σ := by
  have hm (x : ℝ) : x = max x 0 - max (-x) 0 := (max_zero_sub_eq_self x).symm
  simp only [field, signal, profile, Fin.sum_univ_two]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [hm (h i 0), hm (h i 1)]
  ring

/-- The partition function in a field is comparable with the free one,
at all radii at the same time. -/
theorem partition_field_le (h : I → Fin 2 → ℝ) (hq : q ≤ 1) :
    (∫ σ, density g q σ * Real.exp (field h q σ) ∂prior I 2) ≤
      vacuum g q * (2 * Real.exp (4 * variance g (size h) 1)) := by
  let P (s : ℝ) (c : Fin 2) (i : I) : ℝ := max (s * h i c) 0
  have hP (s : ℝ) (c : Fin 2) : 0 ≤ P s c := fun i => le_max_right _ _
  have hb (s : ℝ) (hs : |s| = 1) (c : Fin 2) :
      (∫ σ, density g q σ * Real.cosh (4 * signal (profile (P s c) q) c σ) ∂prior I 2) ≤
        vacuum g q * Real.exp (4 * variance g (size h) 1) := by
    have h₄ : (0 : I → ℝ) ≤ (4 : ℝ) • P s c := fun i => mul_nonneg (by norm_num) (hP s c i)
    have hc := cosh_component g h₄ hq c
    have he (σ : I → Spin 2) : signal (profile ((4 : ℝ) • P s c) q) c σ =
        4 * signal (profile (P s c) q) c σ := by
      simp only [signal, profile, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    simp only [he] at hc
    refine hc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (NonGaussian.Bridge.vacuum_pos g q).le)
    have hle : P s c ≤ size h := fun i => by
      refine (max_le (le_abs_self _) (abs_nonneg _)).trans ?_
      rw [abs_mul, hs, one_mul]
      exact Finset.single_le_sum (f := fun c => |h i c|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ c)
    have hv := variance_window g (hP s c) hle 1
    rw [variance_smul]
    linarith
  have hc (s : ℝ) (c : Fin 2) : Continuous fun σ : I → Spin 2 =>
      density g q σ * Real.cosh (4 * signal (profile (P s c) q) c σ) :=
    (density_continuous g q).mul
      (Real.continuous_cosh.comp (continuous_const.mul (signal_cont _ c)))
  have hf : Continuous (field h q) := by
    unfold field coord
    fun_prop
  have h₁ := hb 1 (by simp) 0
  have h₂ := hb (-1) (by simp) 0
  have h₃ := hb 1 (by simp) 1
  have h₄ := hb (-1) (by simp) 1
  have hi (s : ℝ) (c : Fin 2) := compact_integrable (hc s c)
  let F (s : ℝ) (c : Fin 2) (σ : I → Spin 2) : ℝ :=
    density g q σ * Real.cosh (4 * signal (profile (P s c) q) c σ)
  have hj (s : ℝ) (c : Fin 2) : Integrable (F s c) (prior I 2) := hi s c
  have e₁ := integral_add (hj 1 0) (hj (-1) 0)
  have e₂ := integral_add (f := fun σ => F 1 0 σ + F (-1) 0 σ) ((hj 1 0).add (hj (-1) 0)) (hj 1 1)
  have e₃ := integral_add (f := fun σ => F 1 0 σ + F (-1) 0 σ + F 1 1 σ)
    (((hj 1 0).add (hj (-1) 0)).add (hj 1 1)) (hj (-1) 1)
  rw [e₂, e₁] at e₃
  have hm : (∫ σ, density g q σ * Real.exp (field h q σ) ∂prior I 2) ≤
      ∫ σ, 1 / 2 * (F 1 0 σ + F (-1) 0 σ + F 1 1 σ + F (-1) 1 σ) ∂prior I 2 := by
    refine integral_mono (compact_integrable ((density_continuous g q).mul
      (Real.continuous_exp.comp hf)))
      ((((hj 1 0).add (hj (-1) 0)).add (hj 1 1)).add (hj (-1) 1) |>.const_mul (1 / 2 : ℝ))
      fun σ => ?_
    change density g q σ * Real.exp (field h q σ) ≤ _
    rw [field_split]
    refine (mul_le_mul_of_nonneg_left (exp_four _ _ _ _) (density_pos g q σ).le).trans
      (le_of_eq ?_)
    simp only [F, P, one_mul, neg_one_mul]
    ring
  rw [integral_const_mul, e₃] at hm
  refine hm.trans ?_
  change (∫ σ, F 1 0 σ ∂prior I 2) ≤ _ at h₁
  change (∫ σ, F (-1) 0 σ ∂prior I 2) ≤ _ at h₂
  change (∫ σ, F 1 1 σ ∂prior I 2) ≤ _ at h₃
  change (∫ σ, F (-1) 1 σ ∂prior I 2) ≤ _ at h₄
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
