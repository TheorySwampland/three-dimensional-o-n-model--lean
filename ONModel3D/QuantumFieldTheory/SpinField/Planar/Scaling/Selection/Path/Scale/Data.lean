module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Operator
import Mathlib.Analysis.Calculus.MeanValue

/-! Analytic field estimates with one loss of weight. Restriction to a
weaker weight commutes with evaluation, including at the reserve weights.
Only a bound at the initial table and one derivative estimate are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]

/-- A fixed reserve below the target interval of weights. -/
structure Reserve (A : Operator E T) (z : ∀ r, T r) (C R : ℝ) where
  project : ∀ r s, T s →L[ℝ] T r
  bounded : ∃ B : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ‖z r‖ ≤ B
  inside : ∀ r ∈ Ioc (0 : ℝ) 1, closedBall (z r) R ⊆ A.domain r
  initial : ∀ r ∈ Ioc (-1 : ℝ) 1, ∀ s ∈ Ioo (-1) r, project r s (z s) = z r
  size : ∀ r ∈ Ioc (-1 : ℝ) 1, ∀ s ∈ Ioo (-1) r,
    ‖A.response r s (z s)‖ ≤ C / (r - s)
  derivative : ∀ r ∈ Ioc (-1 : ℝ) 1, ∀ s ∈ Ioo (-1) r,
    ∀ x ∈ closedBall (z s) R, DifferentiableAt ℝ (A.response r s) x ∧
      ‖fderiv ℝ (A.response r s) x‖ ≤ C / (r - s)
  input : ∀ r ∈ Ioc (-1 : ℝ) 1, ∀ s ∈ Ioo (-1) r, ∀ p ∈ Ioo (-1) s,
    ∀ x ∈ closedBall (z p) R, A.response r s (project s p x) = A.response r p x
  output : ∀ r ∈ Ioc (-1 : ℝ) 1, ∀ s ∈ Ioo (-1) r, ∀ p ∈ Ioo (-1) s,
    ∀ x ∈ closedBall (z p) R, (project r s).comp (A.response s p x) = A.response r p x

variable {A : Operator E T} {z : ∀ r, T r} {C R : ℝ} {J : Reserve A z C R}
    {X : ∀ r, ℝ → T r} {u v : ℝ → E} {a b r s t y : ℝ}

theorem Reserve.loss (J : Reserve A z C R) (hr : r ∈ Ioc (-1 : ℝ) 1) (hs : s ∈ Ioo (-1) r)
    {x y : T s} (hx : x ∈ closedBall (z s) R) (hy : y ∈ closedBall (z s) R) :
    ‖A.response r s x - A.response r s y‖ ≤ C / (r - s) * ‖x - y‖ :=
  (convex_closedBall (z s) R).norm_image_sub_le_of_norm_fderiv_le
    (fun v hv => (J.derivative r hr s hs v hv).1)
    (fun v hv => (J.derivative r hr s hs v hv).2) hy hx

/-- A path defined on a wedge of available weights and lengths.
The function may be arbitrary outside this domain. -/
structure Piece (J : Reserve A z C R) (u : ℝ → E) (a : ℝ) (X : ∀ r, ℝ → T r) : Prop where
  continuous : ∀ ⦃r t⦄, Window u a r t → ContinuousOn (X r) (Icc 0 t)
  close : ∀ ⦃r t⦄, Window u a r t → X r t ∈ closedBall (z r) R
  project : ∀ ⦃r s t⦄, Window u a s t → s < r → r ≤ 1 → J.project r s (X s t) = X r t

namespace Piece

theorem narrow (h : Piece J u b X) (ha : a ≤ b) : Piece J u a X where
  continuous _ _ hw := h.continuous (hw.extend ha)
  close _ _ hw := h.close (hw.extend ha)
  project _ _ _ hw := h.project (hw.extend ha)

theorem constant (J : Reserve A z C R) (hr : 0 ≤ R) (u : ℝ → E) (a : ℝ) :
    Piece J u a (fun r _ => z r) where
  continuous _ _ _ := continuousOn_const
  close _ _ _ := mem_closedBall_self hr
  project r s _ hw hs hr' := J.initial r (hw.raise hs.le hr').weight s ⟨hw.weight.1, hs⟩

theorem response (h : Piece J u a X) (hv : Travel v u)
    (hs : Window u a s t) (hsr : s < r) (hr : r ≤ 1) :
    ContinuousOn (fun y => A.response r s (X s y)) (Icc 0 t) :=
  fun y hy => (J.derivative _ (hs.raise hsr.le hr).weight _ ⟨hs.weight.1, hsr⟩ _
    (h.close (hs.earlier hv hy))).1.continuousAt.comp_continuousWithinAt (h.continuous hs y hy)

theorem response_eq (h : Piece J u a X) {p : ℝ}
    (hs : Window u a s t) (hp : Window u a p t)
    (hsr : s < r) (hpr : p < r) (hr : r ≤ 1) :
    A.response r s (X s t) = A.response r p (X p t) := by
  have hr' := (hs.raise hsr.le hr).weight
  rcases lt_trichotomy s p with he | rfl | he
  · rw [← h.project hs he hp.weight.2]
    exact (J.input _ hr' _ ⟨hp.weight.1, hpr⟩ _ ⟨hs.weight.1, he⟩ _ (h.close hs)).symm
  · rfl
  rw [← h.project hp he hs.weight.2]
  exact J.input _ hr' _ ⟨hs.weight.1, hsr⟩ _ ⟨hp.weight.1, he⟩ _ (h.close hp)

end Piece
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale
end
