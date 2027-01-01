module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top.Bonds

/-! Realize an indexed retuning by a single map on the magnetic legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} [Fintype κ] {F F' : Frame κ} {b : Book κ}
    {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {A C Δ u : ℝ}
    {U : Atlas.Space} {w y : Family} {M : Model F} {K : ℝ} {ρ t : Spacing}

open Mixed.Terminal (Same Smaller chart edit magnify law_changes)

omit [Fintype κ] in
theorem Bonds.chart_eq (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2) (h : Bonds w y) :
    ∃ f : Leg → Spacing, Smaller f ∧ y = chart f w := by
  classical
  obtain ⟨g,rfl,hg⟩ := h
  let has (x : Leg) := ∃ i, w.2 i = .inl x
  let f (x : Leg) : Spacing := if h : has x then ⟨(g h.choose).first,(g h.choose).first_pos⟩ else x.2.1
  have hi (x : Leg) (i) (h : w.2 i = .inl x) : (f x).val = (g i).first := by
    have h' : has x := ⟨i,h⟩
    have he : h'.choose = i := Tree.injective hf.one F.ratio_ge hw (h'.choose_spec.trans h.symm)
    unfold f
    rw [dite_eq_left h']
    exact congrArg (fun i => (g i).first) he
  refine ⟨f,fun x => ?_,?_⟩
  · by_cases h : has x
    · rw [hi x _ h.choose_spec]
      exact (hg _).2.2.2.1.trans_eq (congrArg Item.first h.choose_spec)
    simp [f,h]
  suffices g = edit f ∘ w.2 by rw [this]; rfl
  funext i
  obtain ⟨h₁,h₂,h₃,_,h₄⟩ := hg i
  dsimp only [Function.comp_apply]
  cases e : w.2 i with
  | inl x =>
    have hh := hi x i e
    rw [e] at h₁ h₂ h₃
    cases e' : g i with
    | inl z =>
      rw [e'] at h₁ h₃ hh
      exact congrArg Sum.inl (Prod.ext h₁ (Prod.ext (Subtype.ext hh.symm) h₃))
    | inr z => rw [e'] at h₂; exact (Nat.succ_ne_zero _ h₂).elim
  | inr x =>
    rw [e] at h₁ h₂ h₄
    have hh := h₄ (Nat.succ_ne_zero _)
    cases e' : g i with
    | inl z => rw [e'] at h₂; exact (Nat.succ_ne_zero _ h₂.symm).elim
    | inr z =>
      rw [e'] at h₁ h₂ hh
      exact congrArg Sum.inr (Prod.ext h₁ (Prod.ext (Subtype.ext hh) (Nat.succ.inj h₂)))

theorem cost (δ : ℝ) (w : Family) (f : Leg → Spacing) :
    factor δ w = factor δ (chart f w) * ∏ i, Mixed.Terminal.factor (magnify δ f) (w.2 i) := by
  unfold factor
  change _ = (∏ i : Fin w.1, (edit f (w.2 i)).first ^ δ) * _
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (w.2 i).first ^ δ = (edit f (w.2 i)).first ^ δ * _
  cases w.2 i with
  | inl x =>
    change x.2.1.val ^ δ = (f x).val ^ δ * (x.2.1.val/(f x).val)^δ
    rw [Real.div_rpow x.2.1.property.le (f x).property.le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos (f x).property δ).ne']
  | inr x => exact (mul_one _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top
end
