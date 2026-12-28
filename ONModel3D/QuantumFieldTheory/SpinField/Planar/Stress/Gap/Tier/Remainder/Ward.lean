module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Definition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Cancellation of the index and radial derivatives

An angular half turn of a fixed vector uses finitely many components
even on an algebraic tower. Differentiate these scalar coefficients
before pairing them with the original kernel. The radial term cancels
the dilation in the special conformal identity, and the remaining
angular term cancels by the rotational identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Ward

open scoped ContDiff

/-- The scalar factor in the normalized kernel, before the central sign. -/
def radial (d : ℝ) (z : Space) : ℝ := ‖z‖ ^ (2*d)

def normal (z : Space) : Space := ‖z‖⁻¹ • z

theorem radial_sq (d : ℝ) : radial d = fun z => (‖z‖^2)^d := by
  funext z
  rw [radial, Real.rpow_mul (norm_nonneg z), Real.rpow_two]

theorem radial_analytic (d : ℝ) {z : Space} (hz : z ≠ 0) : AnalyticAt ℝ (radial d) z := by
  rw [radial_sq]
  apply ContDiffAt.analyticAt
  exact (contDiffAt_id.norm_sq ℝ).rpow_const_of_ne (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))

theorem radial_deriv (d : ℝ) {z : Space} (hz : z ≠ 0) (u : Space) :
    fderiv ℝ (radial d) z u = radial d z * (2/‖z‖ * d * ⟪normal z,u⟫_ℝ) := by
  have hp := norm_pos_iff.mpr hz
  have h₂ : 0 < ‖z‖ ^ 2 := by positivity
  have he := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.rpow_const
    (p := d) (Or.inl h₂.ne')).fderiv
  rw [radial_sq,he,smul_apply,smul_eq_mul,two_smul,add_apply,
    innerSL_apply_apply,normal,real_inner_smul_left,Real.rpow_sub h₂,Real.rpow_one]
  field_simp
  ring

variable {E : Type} [AddCommGroup E] [Module ℝ E] {V : Submodule ℝ E}
    {G : Space → Form E} {P L S : Space → Module.End ℝ E}
    {M : Space → Space → Module.End ℝ E} {x y : E} {d : ℝ} {z : Space}

/-- Finite expansion of `S(z)y` and the right logarithmic derivative of
the half turn. The coefficient space need not have a norm. -/
structure Angular (V : Submodule ℝ E) (S : Space → Module.End ℝ E)
    (M : Space → Space → Module.End ℝ E) (y : E) where
  n : ℕ
  Y : Fin n → E
  mem : ∀ i, Y i ∈ V
  c : Fin n → Space → ℝ
  analytic : ∀ i, ∀ z ≠ 0, AnalyticAt ℝ (c i) z
  value : ∀ z ≠ 0, (∑ i, c i z • Y i) = S z y
  turn : ∀ z ≠ 0, ∀ u, (∑ i, (fderiv ℝ (c i) z u) • Y i) =
    -(2/‖z‖) • M z u (S z y)

/-- The original two-point translation identity, the special conformal
identity with parameter reflected in the separation, and the identity
for its tangent rotation. -/
structure Law (V : Submodule ℝ E) (G : Space → Form E)
    (P L S : Space → Module.End ℝ E) (M : Space → Space → Module.End ℝ E)
    (d : ℝ) : Prop where
  analytic : ∀ x ∈ V, ∀ y ∈ V, ∀ z ≠ 0, AnalyticAt ℝ (fun w => G w x y) z
  derivative : ∀ x ∈ V, ∀ y ∈ V, ∀ z ≠ 0, ∀ u,
    fderiv ℝ (fun w => G w x y) z u = G z (P u x + L u x) y
  closed : ∀ z ≠ 0, ∀ y ∈ V, S z y ∈ V
  special : ∀ x ∈ V, ∀ y ∈ V, ∀ z ≠ 0, ∀ u,
    G z (P u x) y =
      2/‖z‖ * (G z (M z u x) y - d * ⟪normal z,u⟫_ℝ * G z x y)
  rotation : ∀ x ∈ V, ∀ y ∈ V, ∀ z ≠ 0, ∀ u, G z (M z u x) y = G z x (M z u y)

def twisted (G : Space → Form E) (S : Space → Module.End ℝ E) (x y : E)
    (z : Space) : ℝ := G z x (S z y)

theorem Angular.twisted_eq (p : Angular V S M y) (G : Space → Form E)
    (x : E) (hz : z ≠ 0) :
    twisted G S x y =ᶠ[𝓝 z] fun w => ∑ i, p.c i w * G w x (p.Y i) := by
  filter_upwards [eventually_ne_nhds hz] with w hw
  rw [twisted, ← p.value w hw]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem Law.twisted_analytic (h : Law V G P L S M d)
    (hx : x ∈ V) (p : Angular V S M y) (hz : z ≠ 0) :
    AnalyticAt ℝ (twisted G S x y) z := by
  refine AnalyticAt.congr ?_ (p.twisted_eq G x hz).symm
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (p.analytic i _ hz).mul (h.analytic _ hx _ (p.mem i) _ hz)

theorem Law.twisted_derivative (h : Law V G P L S M d)
    (hx : x ∈ V) (p : Angular V S M y) (hz : z ≠ 0) (u : Space) :
    fderiv ℝ (twisted G S x y) z u =
      G z (P u x + L u x) (S z y) + -(2/‖z‖) * G z x (M z u (S z y)) := by
  let g (i : Fin p.n) (w : Space) := G w x (p.Y i)
  have hc (i) := (p.analytic i z hz).differentiableAt
  have hg (i) : DifferentiableAt ℝ (g i) z :=
    (h.analytic _ hx _ (p.mem i) _ hz).differentiableAt
  rw [(p.twisted_eq G x hz).fderiv_eq,
    fderiv_fun_sum (A := fun i w => p.c i w * g i w) (fun i _ => (hc i).mul (hg i)),
    sum_apply]
  have he (i : Fin p.n) : fderiv ℝ (fun w => p.c i w * g i w) z u =
      p.c i z * G z (P u x + L u x) (p.Y i) +
      (fderiv ℝ (p.c i) z u) * G z x (p.Y i) := by
    rw [fderiv_fun_mul (hc i) (hg i), add_apply,smul_apply,
      smul_apply,smul_eq_mul,smul_eq_mul]
    unfold g
    rw [h.derivative x hx _ (p.mem i) _ hz]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  have h₁ := congrArg (G z (P u x + L u x)) (p.value z hz)
  have h₂ := congrArg (G z x) (p.turn z hz u)
  simp only [map_sum,map_smul,smul_eq_mul] at h₁ h₂
  exact congrArg₂ (· + ·) h₁ h₂

theorem remove_eq (G : Space → Form E) (S : Space → Module.End ℝ E)
    (m : ℕ) (d : ℝ) (x y : E) (hz : z ≠ 0) :
    (fun w => remove G S m d w x y) =ᶠ[𝓝 z]
      (fun w => radial d w * ((-1:ℝ)^m * twisted G S x y w)) := by
  filter_upwards [eventually_ne_nhds hz] with w hw
  rw [remove_apply hw, twisted,radial,mul_assoc]

theorem Law.analytic_remove (h : Law V G P L S M d)
    (hx : x ∈ V) (p : Angular V S M y) (hz : z ≠ 0) (m : ℕ) :
    AnalyticAt ℝ (fun w => remove G S m d w x y) z :=
  ((radial_analytic d hz).mul
    (analyticAt_const.mul (h.twisted_analytic hx p hz))).congr (remove_eq _ _ _ _ _ _ hz).symm

theorem Law.first (h : Law V G P L S M d) (hx : x ∈ V) (hy : y ∈ V)
    (p : Angular V S M y) (hz : z ≠ 0) (m : ℕ) (u : Space) :
    fderiv ℝ (fun w => remove G S m d w x y) z u = remove G S m d z (L u x) y := by
  have hc := (h.twisted_analytic hx p hz).differentiableAt
  have hd : DifferentiableAt ℝ (fun w => (-1:ℝ)^m * twisted G S x y w) z :=
    hc.const_mul _
  rw [(remove_eq G S m d x y hz).fderiv_eq,
    fderiv_fun_mul (radial_analytic d hz).differentiableAt hd,
    add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    radial_deriv d hz]
  have he : fderiv ℝ (fun w => (-1:ℝ)^m * twisted G S x y w) z u =
      (-1:ℝ)^m * fderiv ℝ (twisted G S x y) z u := by
    change fderiv ℝ (((-1:ℝ)^m) • twisted G S x y) z u = _
    rw [fderiv_const_smul_field, Pi.smul_apply,smul_apply,smul_eq_mul]
  rw [he,h.twisted_derivative hx p hz u,map_add,LinearMap.add_apply,
    h.special _ hx _ (h.closed _ hz _ hy) _ hz u,
    h.rotation _ hx _ (h.closed _ hz _ hy) _ hz u,remove_apply hz,twisted,radial]
  ring

/-- Exchange the two endpoints to obtain the sign on the second derivative. -/
theorem Law.second (h : Law V G P L S M d) (hx : x ∈ V) (hy : y ∈ V)
    (p : Angular V S M x) (hz : z ≠ 0) (m : ℕ) (u : Space) (hl : L u y ∈ V)
    (he : ∀ a ∈ V, ∀ b ∈ V, ∀ w, remove G S m d (-w) a b = remove G S m d w b a) :
    fderiv ℝ (fun w => remove G S m d w x y) z u = -remove G S m d z x (L u y) := by
  let f (w : Space) := remove G S m d w y x
  have hd : DifferentiableAt ℝ f (-z) :=
    (h.analytic_remove hy p (neg_ne_zero.mpr hz) m).differentiableAt
  have hneg : HasFDerivAt (fun w : Space => -w) (-ContinuousLinearMap.id ℝ Space) z :=
    (hasFDerivAt_id z).neg
  have h' := (hd.hasFDerivAt.comp z hneg).fderiv
  have hf : (fun w => remove G S m d w x y) = f ∘ (fun w => -w) :=
    funext fun w => (he y hy x hx w).symm
  rw [hf,h',ContinuousLinearMap.comp_apply,neg_apply,ContinuousLinearMap.id_apply,map_neg]
  exact congrArg Neg.neg ((h.first hy hx p (neg_ne_zero.mpr hz) m u).trans
    (he _ hl _ hx z))

end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
