module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Regular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Isotropy determines the norms of the first and second great-circle
derivatives. Antipodal symmetry then bounds the diameter difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Point 2 → E} {f : ℝ → E} {x y z w : Point 2}

theorem d_inner_left (hf : ContDiff ℝ ∞ f) (a : E) :
    deriv (fun t => ⟪f t, a⟫) = fun t => ⟪deriv f t, a⟫ := by
  funext t
  simpa using (((hf.differentiable (by simp) t).hasDerivAt).inner ℝ
    (hasDerivAt_const t a)).deriv

theorem d_inner_right (hf : ContDiff ℝ ∞ f) (a : E) :
    deriv (fun t => ⟪a, f t⟫) = fun t => ⟪a, deriv f t⟫ := by
  simpa only [real_inner_comm a] using d_inner_left hf a

theorem first_inner_left (hf : Regular F) (ho : Ortho x y) (a : E) :
    first (fun p => ⟪F p, a⟫) x y = ⟪first F x y, a⟫ :=
  congrFun (d_inner_left (hf.smooth ho) a) 0

theorem first_inner_right (hf : Regular F) (ho : Ortho x y) (a : E) :
    first (fun p => ⟪a, F p⟫) x y = ⟪a, first F x y⟫ :=
  congrFun (d_inner_right (hf.smooth ho) a) 0

theorem second_inner_left (hf : Regular F) (ho : Ortho x y) (a : E) :
    second (fun p => ⟪F p, a⟫) x y = ⟪second F x y, a⟫ := by
  change deriv (deriv (fun t => ⟪(F ∘ arc x y) t, a⟫)) 0 = _
  rw [d_inner_left (hf.smooth ho), d_inner_left (hf.smooth_deriv ho)]
  rfl

theorem second_inner_right (hf : Regular F) (ho : Ortho x y) (a : E) :
    second (fun p => ⟪a, F p⟫) x y = ⟪a, second F x y⟫ := by
  change deriv (deriv (fun t => ⟪a, (F ∘ arc x y) t⟫)) 0 = _
  rw [d_inner_right (hf.smooth ho), d_inner_right (hf.smooth_deriv ho)]
  rfl

theorem Isotropic.first_sq (hi : Isotropic F) (hf : Regular F) (ho : Ortho x y) (ha : Ortho z w) :
    ‖first F x y‖ ^ 2 = ‖first F z w‖ ^ 2 := by
  have he (t : ℝ) : ⟪first F x y, (F ∘ arc x y) t⟫ = ⟪first F z w, (F ∘ arc z w) t⟫ := by
    have h := congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun s => hi.compare ho ha s t)
    exact (first_inner_left hf ho _).symm.trans (h.trans (first_inner_left hf ha _))
  have h := congrArg (fun f : ℝ → ℝ => deriv f 0) (funext he)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact (first_inner_right hf ho _).symm.trans (h.trans (first_inner_right hf ha _))

theorem Isotropic.second_sq (hi : Isotropic F) (hf : Regular F) (ho : Ortho x y) (ha : Ortho z w) :
    ‖second F x y‖ ^ 2 = ‖second F z w‖ ^ 2 := by
  have he (t : ℝ) : ⟪second F x y, (F ∘ arc x y) t⟫ = ⟪second F z w, (F ∘ arc z w) t⟫ := by
    have h := congrArg (fun f : ℝ → ℝ => deriv (deriv f) 0) (funext fun s => hi.compare ho ha s t)
    exact (second_inner_left hf ho _).symm.trans (h.trans (second_inner_left hf ha _))
  have h := congrArg (fun f : ℝ → ℝ => deriv (deriv f) 0) (funext he)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact (second_inner_right hf ho _).symm.trans (h.trans (second_inner_right hf ha _))

def Antipodal (F : Point 2 → E) : Prop :=
  ∀ x, radius x = 1 → F (-x) = F x

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem Antipodal.period (hp : Antipodal F) (ho : Ortho x y) (t : ℝ) :
    (F ∘ arc x y) (t + π) = (F ∘ arc x y) t := by
  rw [Function.comp_apply, arc_period, hp _ (ho.rotated t).left, Function.comp_apply]

theorem chord_first (hf : Regular F) (hi : Isotropic F) (hp : Antipodal F) (ho : Ortho x y) :
    ‖F y - F x‖ ≤ ‖first F x y‖ := by
  have hz := hp.period ho 0
  rw [zero_add] at hz
  simpa only [Function.comp_apply, arc_quarter, arc_zero] using
    quarter (hi.stationary ho) hz (hf.has_first ho)

theorem first_second (hf : Regular F) (hi : Isotropic F) (hp : Antipodal F) (ho : Ortho x y) :
    2 * ‖first F x y‖ ≤ ‖second F x y‖ :=
  acceleration (hi.stationary ho) (hp.period ho)
    (fun t => ((hf.smooth ho).differentiable (by simp) t).hasDerivAt)
    (hf.has_second ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
