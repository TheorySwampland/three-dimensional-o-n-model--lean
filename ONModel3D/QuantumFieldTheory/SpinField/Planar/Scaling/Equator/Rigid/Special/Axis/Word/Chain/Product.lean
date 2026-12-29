module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Clock

/-! Ordered bounded insertions are continuous up to all real times and
jointly holomorphic on the product of upper half-planes of the gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Filter Set Complex
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E}

def chain (C : ℂ → E →L[ℂ] E) (Ω : E) :
    (n : ℕ) → (Fin n → ℂ) → (Fin n → E →L[ℂ] E) → E
  | 0, _, _ => Ω
  | n+1, z, B => C (z 0) (B 0 (chain C Ω n (Fin.tail z) (Fin.tail B)))

variable (h : Clock C Ω)

include h

theorem Clock.short {z : ℂ} (hz : 0 ≤ z.im) (x : E) : ‖C z x‖ ≤ ‖x‖ :=
  ((C z).le_of_opNorm_le (h.bound hz) x).trans_eq (one_mul _)

theorem Clock.follow {X : Type*} [TopologicalSpace X] {s : Set X}
    {z : X → ℂ} {f : X → E} (hz : ContinuousOn z s) (hs : ∀ x ∈ s, 0 ≤ (z x).im)
    (hf : ContinuousOn f s) : ContinuousOn (fun x => C (z x) (f x)) s := by
  intro x hx
  have h₁ := ((h.strong (f x)).comp hz hs) x hx
  have h₂ : Tendsto (fun y => C (z y) (f y - f x)) (𝓝[s] x) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp (hf x hx))
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact h.short (hs y hy) _
  simpa only [ContinuousWithinAt, Function.comp_def, map_sub,sub_add_cancel,zero_add] using
    h₂.add h₁

theorem Clock.chain_bound {R : ℝ} (hr : 0 ≤ R) {n : ℕ} (z : Fin n → ℂ)
    (B : Fin n → E →L[ℂ] E) (hz : ∀ i, 0 ≤ (z i).im) (hb : ∀ i, ‖B i‖ ≤ R) :
    ‖chain C Ω n z B‖ ≤ R^n := by
  induction n with
  | zero => rw [chain,h.unit,pow_zero]
  | succ n ih =>
    rw [chain,pow_succ']
    refine (h.short (hz 0) _).trans (((B 0).le_opNorm _).trans ?_)
    exact mul_le_mul (hb 0)
      (ih (Fin.tail z) (Fin.tail B) (fun i => hz i.succ) (fun i => hb i.succ)) (norm_nonneg _) hr

theorem Clock.chain_continuous (n : ℕ) (B : Fin n → E →L[ℂ] E) :
    ContinuousOn (fun z => chain C Ω n z B) {z | ∀ i, 0 ≤ (z i).im} := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    have ht : Continuous (fun z : Fin (n+1) → ℂ => Fin.tail z) :=
      continuous_pi fun j => continuous_apply j.succ
    have hu := (ih (Fin.tail B)).comp ht.continuousOn
      (show MapsTo _ {z | ∀ i, 0 ≤ (z i).im} _ from fun _ hz j => hz j.succ)
    exact h.follow (continuous_apply 0).continuousOn (fun _ hz => hz 0)
      ((B 0).continuous.comp_continuousOn hu)

theorem Clock.chain_differentiable (n : ℕ) (B : Fin n → E →L[ℂ] E) :
    DifferentiableOn ℂ (fun z => chain C Ω n z B) {z | ∀ i, 0 < (z i).im} := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    have ht : Differentiable ℂ (fun z : Fin (n+1) → ℂ => Fin.tail z) :=
      differentiable_pi.mpr fun j => differentiable_apply j.succ
    have hu := (ih (Fin.tail B)).comp ht.differentiableOn
      (show MapsTo _ {z | ∀ i, 0 < (z i).im} _ from fun _ hz j => hz j.succ)
    have h₀ := h.differentiable.comp (differentiable_apply 0).differentiableOn
      (show MapsTo _ {z : Fin (n+1) → ℂ | ∀ i, 0 < (z i).im} _ from fun _ hz => hz 0)
    exact h₀.clm_apply ((B 0).differentiable.comp_differentiableOn hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
