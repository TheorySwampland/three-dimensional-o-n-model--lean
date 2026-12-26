module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Regularity
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Curvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At every point where the gradient has a derivative, it is symmetric,
and the envelope bounds pass to its quadratic form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential

open Filter

variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)
variable {K : Set (ι → ℝ)} {U : (ι → ℝ) → (ι → ℝ) → ℝ} {A B : ℝ}
  {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (ι → ℝ)}

variable {w : ι → ℝ} {D : (ι → ℝ) →L[ℝ] (ι → ℝ)}

theorem hessian_symmetric (hf : ∀ x, HasFDerivAt f (dotProductCLM (g x)) x)
    (hD : HasFDerivAt g D w) (a b : E) : dotProduct (D a) b = dotProduct (D b) a := by
  have hd : HasFDerivAt (fun x => dotProductCLM (g x)) ((dotProductCLM (ι := ι)).comp D) w :=
    (dotProductCLM (ι := ι)).hasFDerivAt.comp w hD
  exact second_derivative_symmetric_of_eventually_of_real (.of_forall hf) hd a b

/-- The second derivative along the line through `w` with direction `a`. -/
theorem curvature_line (hf : ∀ x, HasFDerivAt f (dotProductCLM (g x)) x)
    (hD : HasFDerivAt g D w) (a : E) :
    HasCurvature (fun t : ℝ => f (w + t • a)) (dotProduct (D a) a) := by
  have hr (t : ℝ) : HasDerivAt (fun r : ℝ => w + r • a) a t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const a).const_add w
  refine ⟨fun t => dotProduct (g (w + t • a)) a, fun t => ?_, ?_⟩
  · exact (hf _).comp_hasDerivAt t (hr t)
  · have h := hD.comp_hasDerivAt_of_eq 0 (hr 0) (by simp)
    exact (dotProductCLM.flip a).hasFDerivAt.comp_hasDerivAt 0 h

/-- A two-sided second difference bound gives the same bounds on the
second directional derivative, with no factor lost. -/
theorem hessian_bounds (hf : ∀ x, HasFDerivAt f (dotProductCLM (g x)) x)
    (hD : HasFDerivAt g D w)
    (h1 : ∀ v, 2 * f w + A * dotProduct v v ≤ f (w + v) + f (w - v))
    (h2 : ∀ v, f (w + v) + f (w - v) ≤ 2 * f w + B * dotProduct v v) (a : E) :
    A * dotProduct a a ≤ dotProduct (D a) a ∧ dotProduct (D a) a ≤ B * dotProduct a a := by
  have hF := (curvature_line hf hD a).add (curvature_line hf hD (-a))
  simp only [map_neg, neg_dotProduct_neg, smul_neg, ← sub_eq_add_neg] at hF
  have h0 (C : ℝ) : 2 * f w + C * dotProduct a a * (0:ℝ) ^ 2 =
      f (w + (0:ℝ) • a) + f (w - (0:ℝ) • a) := by simp [two_mul]
  have he (C t : ℝ) : C * dotProduct a a * t ^ 2 = C * dotProduct (t • a) (t • a) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hl := (HasCurvature.quadratic (2 * f w) (A * dotProduct a a)).mono hF (h0 A)
    (fun t => by rw [he]; exact h1 _)
  have hu := hF.mono (HasCurvature.quadratic (2 * f w) (B * dotProduct a a)) (h0 B).symm
    (fun t => by rw [he]; exact h2 _)
  constructor <;> linarith only [hl, hu]

theorem Envelope.hessian (h : Envelope K U A f g)
    (hu : ∀ y ∈ K, ∀ z v, U y (z + v) + U y (z - v) ≤ 2 * U y z + B * dotProduct v v)
    (hf : ∀ x, HasFDerivAt f (dotProductCLM (g x)) x)
    (hD : HasFDerivAt g D w) (a : E) :
    -A * dotProduct a a ≤ dotProduct (D a) a ∧ dotProduct (D a) a ≤ B * dotProduct a a := by
  refine hessian_bounds hf hD (fun v => ?_) (h.second hu w) a
  have hm := h.lower w (-v)
  rw [dotProduct_neg, neg_dotProduct_neg, ← sub_eq_add_neg w v] at hm
  linarith only [hm, h.lower w v]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential
end
