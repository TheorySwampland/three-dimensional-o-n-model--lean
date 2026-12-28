module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling.Transfer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Assemble the two-way inverse with the calibrated detector. The
stable and unstable source identities are verified directly in the
original two equations, including the signs of the posterior reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling

open Green Resolvent Real Filter Finset
open scoped Topology

open Posterior (current nextLayer)

variable {E F S U X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : E →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F} {P : E →L[ℝ] X}
    {D : F →L[ℝ] X} {ρ K γ c : ℝ} {T : Potential S U A P ρ K}

namespace Readings

variable (b : Readings T B C)

theorem pin_anchor (h : SplitRight T) (e : X ≃L[ℝ] X) (x : X) :
    pin P F e (b.anchor e x) = x := by
  change e (P (T.anchor (e.symm x))) = x
  rw [h.pin,e.apply_symm_apply]

theorem stationary (h : SplitRight T) (e : X ≃L[ℝ] X) (x : X) :
    nextLayer E C (b.anchor e x) = current A B (b.anchor e x) := by
  apply Prod.ext
  · exact h.fixed (e.symm x)
  change -C (b.central (e.symm x)) = B (T.anchor (e.symm x)) - b.central (e.symm x)
  conv_rhs => rw [b.fixed]
  abel

theorem forward (h : SplitRight T) (u : S) :
    nextLayer E C (b.inject (T.forward u)) = current A B (b.inject u) := by
  apply Prod.ext
  · exact h.forward u
  change -C (b.stable (T.forward u)) = B (T.inject u) - b.stable u
  conv_rhs => rw [b.step]
  abel

theorem retreat (h : SplitRight T) (hc : c ≠ 0) (x : U × F) :
    current A B (reverse T F c (backward T.backward (feed T B) C c x)) =
      nextLayer E C (reverse T F c x) := by
  apply Prod.ext
  · exact h.backward x.1
  change B (T.reverse (T.backward x.1)) -
    c⁻¹ • (c • B (T.reverse (T.backward x.1)) + C x.2) = -C (c⁻¹ • x.2)
  rw [smul_add,inv_smul_smul₀ hc,map_smul,sub_add_eq_sub_sub,sub_self,zero_sub]

theorem jump (h : SplitRight T) (hc : c ≠ 0) (x : E × F) :
    nextLayer E C (b.inject (past T F x)) + current A B (reverse T F c (b.future c x)) +
      nextLayer E C (b.neutral x) = x := by
  apply Prod.ext
  · change T.inject (T.past x.1) + A (T.reverse (T.future x.1)) + T.anchor (P x.1) = _
    rw [← T.right]
    exact h.jump x.1
  change -C (b.stable (T.past x.1)) +
      (B (T.reverse (T.future x.1)) -
        c⁻¹ • (c • (B (T.reverse (T.future x.1)) - x.2 -
          C (b.stable (T.past x.1) + b.central (P x.1))))) +
      -C (b.central (P x.1)) = _
  rw [inv_smul_smul₀ hc,map_add]
  abel

/-- All constants are chosen after the finite coordinate change. -/
theorem assemble (h : SplitRight T) (hc : c ≠ 0) (hg : γ ≤ ρ)
    (hb : ‖backward T.backward (feed T B) C c‖ ≤ exp (-γ))
    (e : X ≃L[ℝ] X) (he : ∀ x, D (b.central x) = e x) :
    ∃ K' > (0:ℝ), ‖nextLayer E C‖+‖current A B‖ ≤ K' ∧
      ∃ T' : Trichotomy S (U × F) (current A B) (nextLayer E C) (pin P F e) γ K',
        SplitRight T' ∧ ∀ x, D (T'.anchor x).2 = x := by
  let d := ‖nextLayer E C‖+‖current A B‖
  let u := ‖b.inject‖ * ‖past T F‖
  let v := ‖reverse T F c‖ * ‖b.future c‖
  let a := ‖b.anchor e‖
  let z := ‖b.neutral‖
  let K' := 1+d+u+v+a+z
  have hd : 0 ≤ d := by unfold d; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have ha : 0 ≤ a := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have bounds : 0 < K' ∧ d ≤ K' ∧ u ≤ K' ∧ v ≤ K' ∧ a ≤ K' ∧ z ≤ K' := by
    unfold K'
    exact ⟨by linarith only [hd,hu,hv,ha,hz],by linarith only [hu,hv,ha,hz],
      by linarith only [hd,hv,ha,hz],by linarith only [hd,hu,ha,hz],
      by linarith only [hd,hu,hv,hz],by linarith only [hd,hu,hv,ha]⟩
  obtain ⟨hK',hl,h₁,h₂,h₃,h₄⟩ := bounds
  let T' : Trichotomy S (U × F) (current A B) (nextLayer E C) (pin P F e) γ K' :=
    { inject := b.inject
      reverse := reverse T F c
      past := past T F
      future := b.future c
      forward := T.forward
      backward := backward T.backward (feed T B) C c
      neutral := b.neutral
      anchor := b.anchor e
      split := b.split h hc e
      propagate := fun x => T.propagate x.1
      return_step := b.return_step h c
      right := fun x => (b.anchor_pin e x).symm
      left := by
        intro x
        rw [b.anchor_pin]
        change b.lift (P (A x.1)) = _
        rw [invariant h]
      stable := T.stable.trans (Real.exp_le_exp.mpr (neg_le_neg hg))
      unstable := hb
      past_bound := h₁
      future_bound := h₂
      neutral_bound := h₄
      anchor_bound := h₃ }
  refine ⟨K',hK',hl,T',⟨b.pin_anchor h e,b.stationary h e,b.forward h,
    retreat h hc,b.jump h hc⟩,?_⟩
  intro x
  change D (b.central (e.symm x)) = x
  rw [he,e.apply_symm_apply]

end Readings

/-- Build the two-sided splitting for the joint dynamics solely
from the potential splitting, a contractive unperturbed posterior
and separation of stationary responses by the actual detector. -/
theorem build [CompleteSpace F] [FiniteDimensional ℝ X] (h : SplitRight T)
    (hρ : 0 < ρ) (hC : ‖C‖ < 1) (hD : Separates T.anchor B C D) :
    ∃ (e : X ≃L[ℝ] X) (γ : ℝ), 0 < γ ∧ γ ≤ ρ ∧
      ∃ K' > (0:ℝ), ‖nextLayer E C‖+‖current A B‖ ≤ K' ∧
        ∃ T' : Trichotomy S (U × F) (current A B) (nextLayer E C) (pin P F e) γ K',
          SplitRight T' ∧ ∀ x, D (T'.anchor x).2 = x := by
  have hs : ‖T.forward‖ ≤ 1 := T.stable.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hρ.le))
  obtain ⟨J,hJ⟩ := solve hs hC (B.comp T.inject)
  obtain ⟨Z,e,hZ,he⟩ := stationary hC hD
  obtain ⟨γ,hγ,hg,c,hc,hb⟩ := rescale hρ T.unstable hC (feed T B)
  let b : Readings T B C := ⟨J,Z,hJ,hZ⟩
  exact ⟨e,γ,hγ,hg,b.assemble h hc.ne' hg hb e he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling
