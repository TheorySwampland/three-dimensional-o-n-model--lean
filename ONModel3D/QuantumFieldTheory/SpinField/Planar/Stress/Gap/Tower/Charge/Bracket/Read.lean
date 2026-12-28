module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Bracket.Flow

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh transpose_integrable)
open WardFlux (jac)
open WardFlux.Single (Killing)
open scoped Topology ContDiff

/-! A directional derivative in the marked point is a configuration
derivative in the first slot. We differentiate before summing the
polarizations, keeping the derivative of the cutoff weight explicit. -/

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι : Type} {Y : ι → PointSource n}
    {τ : Fin 3 × Fin 3 → ι} {H : PointSource.Collection ι}
    {m : ℕ} {l : Fin m → ι} {y : Config 2 m} {x : Point 2}
    {V W : Point 2 → Point 2} {f g : Point 2 → ℝ}

def weightRate (V W : Point 2 → Point 2) (g : Point 2 → ℝ) (x : Point 2) : Tensor :=
  fun a b => fderiv ℝ (fun p => weight W g p a b) x (V x)

private theorem read_ray {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p v : E} {q : ℝ → E}
    (h : DifferentiableAt ℝ F p) (hq : HasDerivAt q v 0) (h₀ : q 0 = p) :
    HasDerivAt (fun t => F (q t)) (fderiv ℝ F p v) 0 := by
  have he : HasFDerivAt F (fderiv ℝ F p) (q 0) := by
    rw [h₀]
    exact h.hasFDerivAt
  exact he.comp_hasDerivAt 0 hq

theorem T_directional (hH : PointSource.Joint ν Y H)
    (hi : Function.Injective (Fin.cons x y)) (l : Fin m → ι)
    (hW : ContDiff ℝ ∞ W) (hg : ContDiff ℝ ∞ g) (hflat : Flat y g) (V : Point 2 → Point 2) :
    fderiv ℝ (fun p => T H τ l y (weight W g p) p) x (V x) =
      ∑ a, ∑ b, (weightRate V W g x a b / 2 *
          H (m+1) (Fin.cons (τ (a,b)) l) (Fin.cons x y) +
        weight W g x a b / 2 * fderiv ℝ (H (m+1) (Fin.cons (τ (a,b)) l))
          (Fin.cons x y) (Pi.single 0 (V x))) := by
  let q := fun t : ℝ => x + t • V x
  let r := fun t : ℝ => (Fin.cons (q t) y : Config 2 (m+1))
  have hq : HasDerivAt q (V x) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (V x)).const_add x
  have h₀ : q 0 = x := by simp [q]
  have hr : HasDerivAt r (Pi.single 0 (V x)) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    cases i using Fin.cases with
    | zero => simp only [r,Fin.cons_zero,Pi.single_eq_same]; exact hq
    | succ i =>
      simp only [r,Fin.cons_succ,Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
      exact hasDerivAt_const _ _
  have h₁ : r 0 = Fin.cons x y := by simp [r,h₀]
  have hs := (smooth_T (τ := τ) (l := l) hH (Fin.cons_injective_iff.mp hi).2 hW hg hflat).differentiable
    (by simp) x
  refine (read_ray hs hq h₀).unique ?_
  unfold T
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
  have hd := read_ray ((component_weight_smooth hW hg a b).differentiable (by simp) x) hq h₀
  have he := read_ray (hH.analytic (Fin.cons (τ (a,b)) l) hi).differentiableAt hr h₁
  have h := (hd.div_const 2).fun_mul he
  rw [h₀,h₁] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
