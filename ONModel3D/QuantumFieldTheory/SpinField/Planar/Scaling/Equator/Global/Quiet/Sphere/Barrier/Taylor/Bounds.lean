module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound multilinear insertions by their own pointwise orders on
the common compact window. Every signed slot costs at most twice
the positive test bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Critical NonGaussian MeasureTheory Set
open Collision (Window)
open Probe (mean covariance cumulant rawMoment partition field)

variable {Q : FieldLaw 2} {q f g k : RealTest} {R A B C : ℝ}

variable {L Z D : ℝ}

structure Bounds (Q : FieldLaw 2) (q : RealTest) (R B Z : ℝ) : Prop where
  one : ∀ {f : RealTest} {a : ℝ}, 0 < a → Local R (B*a) f → |mean Q q f| ≤ Z*a
  two : ∀ {f g : RealTest} {a b : ℝ}, 0 < a → 0 < b → Local R (B*a) f → Local R (B*b) g →
    |covariance Q q f g| ≤ Z*a*b
  three : ∀ {f g k : RealTest} {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
    Local R (B*a) f → Local R (B*b) g → Local R (B*c) k → |cumulant Q q f g k| ≤ Z*a*b*c

theorem Budget.cost (h : Budget Q R L) (hr : 0 < R) (hB : 0 < B)
    {a : ℝ} (ha : 0 < a) (hf : Local R (B*a) f) (hw : Window f) :
    Cost Q (L*R^3*B*a) f := by
  rw [mul_assoc (L*R^3)]
  exact h (mul_pos hB ha) (hf.enlarge hr.le (mul_pos hB ha).le) hw

theorem Budget.extend (h : Budget Q R L) (hr : 0 < R) (hB : 0 < B)
    {a : ℝ} (ha : 0 < a) (hf : Local R (B*a) f) {φ : RealTest → ℝ}
    (hφ : IsLinearMap ℝ φ) (hc : ∀ y, Cost Q (L*R^3*B*a) y → |φ y| ≤ C) :
    |φ f| ≤ 2*C := by
  obtain ⟨g,k,he,hg,hk,h₁,h₂⟩ := hf.split hr (mul_pos hB ha)
  rw [he,hφ.map_sub,two_mul]
  rw [mul_assoc (L*R^3)] at hc
  exact (abs_sub _ _).trans (add_le_add (hc _ (h (mul_pos hB ha) h₁ hg))
    (hc _ (h (mul_pos hB ha) h₂ hk)))

theorem Positive.signed (hy : Positive Q q (L*R^3*B) Z) (h : Budget Q R L)
    (hr : 0 < R) (hB : 0 < B) (hZ : 0 ≤ Z) (hm : FirstZero.RegularLaw Q) (hq : Window q) :
    Bounds Q q R B (8*Z) := by
  constructor
  · intro f a ha hf
    refine (h.extend hr hB ha hf (mean_linear hm hq) (fun _ hv => hy.one ha hv)).trans ?_
    nlinarith only [mul_nonneg hZ ha.le]
  · intro f g a b ha hb hf hg
    have h₁ (x : RealTest) (hx : Cost Q (L*R^3*B*a) x) :
        |covariance Q q x g| ≤ 2*(Z*a*b) :=
      h.extend hr hB hb hg (covariance_right hm hq x) fun _ hv => hy.two ha hb hx hv
    refine (h.extend hr hB ha hf (covariance_left hm hq g) h₁).trans ?_
    nlinarith only [mul_nonneg (mul_nonneg hZ ha.le) hb.le]
  · intro f g k a b c ha hb hc hf hg hk
    have h₁ (x y : RealTest) (hx : Cost Q (L*R^3*B*a) x) (hy' : Cost Q (L*R^3*B*b) y) :
        |cumulant Q q x y k| ≤ 2*(Z*a*b*c) :=
      h.extend hr hB hc hk (cumulant_third hm hq x y)
        fun _ hv => hy.three ha hb hc hx hy' hv
    have h₂ (x : RealTest) (hx : Cost Q (L*R^3*B*a) x) :
        |cumulant Q q x g k| ≤ 2*(2*(Z*a*b*c)) :=
      h.extend hr hB hb hg (cumulant_second hm hq x k) fun y hv => h₁ x y hx hv
    refine (h.extend hr hB ha hf (cumulant_first hm hq g k) h₂).trans_eq ?_
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
end
