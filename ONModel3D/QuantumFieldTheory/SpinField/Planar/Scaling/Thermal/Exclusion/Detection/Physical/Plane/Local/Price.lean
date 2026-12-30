module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Channel.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.CompactSlab

/-! The original positive insertion is uniformly paid for at
both endpoints of a fixed dyadic gap. The upward shift belongs
to the transposed factor after exchanging the two slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory StatisticalMechanics
open Detection.Positive Detection.Positive.Cross
open Detection.Positive.Cross.Signed (Label)
open Selection.Threshold (Fiber)
open Wall (Pair vacuum)
open Wall.Separation (fieldMeasure Window)
open Wall.Separation.Patch (Reading Dominates)
open Wall.Separation.Patch.Density.Retreat (AtSite)
open Axial (far origin)
open Stress.Fixed (prediction prediction_smul)
open scoped Topology

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    {C : ℝ → Frame P l} {R : Label Γ → Requirement P l N} {H : Signed.Sector P Γ}
    {Y : H.Family C R} {k : Label Γ} {m : ℕ} {t δ : ℝ} {L : Filter (ℕ × ι)}

theorem endpoints (hr : Ready Y k m) (hn : Tendsto N l atTop)
    (hl : L ≤ atTop.curry l) (ht : 0 < t) (hm : 2*t < far m)
    (hδ : 0 < δ) (hd : δ ≤ 1) (a : Label Γ) :
    ∃ B > (0:ℝ), ∀ᶠ z in L,
      AtSite ⌊δ*N z.2⌋₊ B 0 (pairs Y k m z a.val).Y ∧
      AtSite ⌊δ*N z.2⌋₊ B (origin (2^m*N z.2)) (pairs Y k m z a.val).X := by
  let d := P.bottom (H.charge a)
  let K := (Y a).K
  let X := Wall.Separation.Patch.Density.point Axial.width (Positive.sample K) d
  let Z := Wall.Separation.Patch.Density.point Axial.width (Positive.sample (Axial.conjugate K)) d
  let c := far m ^ (2*d)
  have hc : 0 < c := by unfold c far; positivity
  have h₁ := (price_of_preparation hn hl (H.positive a).le (Y a).bound.le
    ((Y a).point.preparation (H.positive a).le)).1
  have h₂ := (price_of_preparation (χ := H.adjoint a) hn hl (by rw [H.equal]; exact (H.positive a).le)
    (Y a).bound.le (Y a).adj).1
  rw [H.equal] at h₂
  obtain ⟨B,hB,hb⟩ := h₁.price δ hδ hd
  obtain ⟨D,hD,hj⟩ := h₂.price δ hδ hd
  refine ⟨max B (c*D),hB.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hb,hj,(hr.spans hn ht hm a.val).filter_mono hl,
    (hr a).filter_mono hl] with z h₁ h₂ hs hp
  rw [pairs,hs.exchange_eq.2,hs.exchange_eq.1]
  refine ⟨⟨X z,h₁.1,h₁.2.1,h₁.2.2.trans (le_max_left _ _),?_⟩,
    ⟨c • Z z,h₂.1.smul c,?_,?_,?_⟩⟩
  · rw [QFTInfra.LatticeMaximalCorrelation.shift_zero]
    exact funext hp.1
  · exact fun _ _ he => congrArg (c * ·) (h₂.2.1 he)
  · rw [prediction_smul,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left h₂.2.2 hc.le).trans (le_max_right _ _)
  funext σ
  rw [hp.2,Axial.shifted_eq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
