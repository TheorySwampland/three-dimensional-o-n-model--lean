module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Weight

/-! Transfer the physical errors to the projected system without
amplification by the norm of the ambient projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route

open Reference Reference.Tuning Reference.Boundary Reference.Locality
open Spherical.Projection (System)
open Filter
open scoped Topology Classical

variable {N n m : ℕ} {a : Schedule} {P : Prefix a}
    {W : ℕ → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Tower W N a.r P.C a.L}
    {I : Type} [Fintype I] {g : Observation.Grid n I}
    {Q : FieldLaw 2} {h : Micro F w g Q}
    {X : Fin (m+1) → Type} [∀ i, Fintype (X i)]
    {V : Fin (m+1) → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C K s δ e d α ε : ℝ} {G : System V X E Z C}
    {J : F →L[ℝ] W 0} {b : F} {B : ∀ i, W i}

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 140000

namespace Lift

variable (q : Lift h G J (-1) α) {t : Reflection h} (r : Base h t b B s)

variable (A : Z → F ≃L[ℝ] F) (T : Z → ∀ i, W i ≃L[ℝ] W i)

variable {A T} (p : q.Weights A T)
include r p

theorem perturb (hc : G.Control (a.ρ^2)) (hk : P.C ≤ K) (hu : ‖α‖ ≤ 1)
    (hw : ‖α‖ * δ ≤ K)
    (h₁ : ‖h.D 0-J‖ ≤ e/2) (h₂ : ‖G.J‖ * (‖1-(G.Q 0).comp G.J‖ * 2) ≤ e/2)
    (hd : ∀ z x, ‖T z 0 ((h.D b-J) x)‖ ≤ (K*s+e/2) * ‖A z x‖)
    (ht : ∀ z (j : Fin m) (v : W j.val),
      ‖T z (j.val+1) ((w.D j.val (B j.val) - w.D j.val 0) v)‖ ≤
      δ * ‖B j.val‖ * ‖T z j.val v‖) :
    Perturb G (q.inlet b) (q.tangent B) (a.ρ^2) K s e := by
  have hn := h.regular.nonneg.trans hk
  have hs := (norm_nonneg _).trans r.size_low
  have he := (norm_nonneg _).trans h₁
  have ha : (K*s+e/2) + e/2 = K*s+e := by rw [add_assoc,add_halves]
  refine ⟨hc,?_,q.slope r ((mul_le_of_le_one_left h.regular.nonneg hu).trans hk),
    fun z => (add_le_add (q.source r p (add_nonneg (mul_nonneg hn hs) he) hd z) h₂).trans_eq ha,
    q.spatial r p hw ht hn⟩
  have hh := h.regular.derivative (r.size.trans (le_add_of_nonneg_right P.radius.le))
    (by rw [norm_zero]; exact add_nonneg P.radius.le P.radius.le : ‖(0 : F)‖ ≤ a.r+a.r)
  rw [sub_zero] at hh
  apply LE.le.trans (add_le_add (q.restrict (q.inlet_apply r)) h₂)
  refine (add_le_add ?_ (le_refl _)).trans_eq ha
  exact (norm_sub_le_norm_sub_add_norm_sub _ (h.D 0) _).trans
    (add_le_add (hh.trans (mul_le_mul hk r.size_low (norm_nonneg _) hn)) h₁)

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route
end
