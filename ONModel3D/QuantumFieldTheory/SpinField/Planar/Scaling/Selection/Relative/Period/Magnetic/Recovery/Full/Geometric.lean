module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Observation

/-! Transfer the common geometric rate of all cylinder observations along a bounded table map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : X →L[ℝ] Y) {x : X} {y : Y} {f : Y → ℝ} {L B : ℝ}

theorem geometric_pull (hu : u x = y) (h : Strip.Geometric f y L B) :
    Strip.Geometric (f ∘ u) x (L * ‖u‖) B := by
  subst y
  refine ⟨h.analytic.comp (u.analyticAt _),fun n => ?_⟩
  obtain ⟨s,hs,hs',ho⟩ := mem_nhds_iff.mp h.analytic.eventually_analyticAt
  have he : AnalyticOnNhd ℝ f s := fun _ hx => hs hx
  have hp := hs'.preimage u.continuous
  have hd := u.iteratedFDerivWithin_comp_right (i := n) (x := x)
    (he.contDiffOn hs'.uniqueDiffOn) hs'.uniqueDiffOn hp.uniqueDiffOn ho le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hs' ho,iteratedFDerivWithin_of_isOpen _ hp
    (show x ∈ u ⁻¹' s from ho)] at hd
  rw [hd,mul_pow,← mul_assoc]
  refine le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) ?_
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    mul_le_mul_of_nonneg_right (h.bound n) (pow_nonneg (norm_nonneg u) n)

open Network Network.Flow
open Slot (Mass)
variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {v : ℝ} {η : Wide}
    (hA : 1 ≤ F.protect) (hv : 0 < v) (hv' : v < 1/2) (o : F.Tables)
    {U : Table.Map F.Tone → A → Mass F v}

theorem observation_pull (T : X →L[ℝ] Table.Map F.Tone)
    (ht : T x = F.slice o η.width) (ha : AnalyticAt ℝ U (F.slice o η.width)) :
    ∃ L ≥ (0:ℝ), ∃ B : Letter.Pattern A → ℝ, (∀ i, 0 ≤ B i) ∧
      ∀ i, Strip.Geometric (Cylinder.observation hA hv hv' η o U i ∘ T) x L (B i) := by
  obtain ⟨l,hl,b,hb,hs⟩ := Cylinder.geometric hA hv hv' η o ha
  exact ⟨l*‖T‖,mul_nonneg hl.le (norm_nonneg _),b,hb,fun i => geometric_pull T ht (hs i)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
