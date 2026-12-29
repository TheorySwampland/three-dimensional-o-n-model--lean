module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Information
import Mathlib.Tactic.Linarith

/-! # Opening a bent seam in the conditioning window

The two retained pieces are given to opposite tests. The only
remaining observation of the exterior is the fee for the omitted
sites. A single measurement at both ends splits this fee into three
terms, two of which may involve a growing complement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening

open MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Arm.Opening.Finite (fee compare separate)
open Buffer (price)

namespace Finite

open Finset

variable {Λ W H X V K J B T E : Finset Sweep.Site}
    {R : Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {S : Finset Sweep.Site → ℝ}

theorem slit (hs : Submodular S) (h₀ : S ∅ = 0)
    (hk : K ⊆ W) (hj : J ⊆ W) (hd : Disjoint K J)
    (ha : Disjoint (X ∪ K) (V ∪ J)) (hx : Disjoint X W) (hv : Disjoint V W) :
    cmi S X W V ≤ cmi S (X ∪ K) ∅ (V ∪ J) +
      (S W - S (K ∪ J) + (S (K ∪ J ∪ (X ∪ V)) - S (W ∪ (X ∪ V)))) := by
  have hm := hs.cmi_mono (B := W) subset_union_left subset_union_left ha
  have h₁ := hs.cmi_nonneg_of_disjoint (B := K) (A := X) (C := W \ K)
    (hx.mono_right sdiff_subset)
  have h₂ := hs.cmi_nonneg_of_disjoint (B := J) (A := V) (C := W \ J)
    (hv.mono_right sdiff_subset)
  have h₃ := hs K J
  unfold cmi at *
  simp only [empty_union,union_empty,
    union_sdiff_of_subset hk,union_sdiff_of_subset hj] at *
  rw [show X ∪ K ∪ (W \ K) = X ∪ W by grind] at h₁
  rw [show X ∪ K ∪ W = X ∪ W by grind] at hm
  rw [show V ∪ J ∪ (W \ J) = V ∪ W by grind] at h₂
  rw [show W ∪ (V ∪ J) = V ∪ W by grind,show X ∪ W ∪ (V ∪ J) = W ∪ (X ∪ V) by grind] at hm
  rw [show X ∪ K ∪ (V ∪ J) = K ∪ J ∪ (X ∪ V) by grind]
  rw [disjoint_iff_inter_eq_empty.mp hd,h₀] at h₃
  linarith only [h₀,hm,h₁,h₂,h₃]

theorem charge (h : Law Λ R) (hu : W ∪ X ⊆ Λ) (hd : Disjoint W X)
    (he : H ⊆ W) :
    fee (R ∅) (W \ H) H (Λ \ (W ∪ X)) =
      R ∅ W - R ∅ H + (R ∅ (H ∪ X) - R ∅ (W ∪ X)) := by
  have hf : PureOn (R ∅) Λ := by simpa using h.pure ∅ (empty_subset _)
  have ha (F : Finset Site) (hF : F ⊆ Λ) : R ∅ (Λ \ F) = R ∅ F :=
    hf _ _ disjoint_sdiff_self_left (sdiff_union_of_subset hF)
  rw [fee,sdiff_union_of_subset he,
    show W \ H ∪ (Λ \ (W ∪ X)) = Λ \ (H ∪ X) by grind [Finset.disjoint_left],
    ha _ (by grind),ha _ hu]

theorem prior (h : Law Λ R) (hu : W ∪ X ⊆ Λ) (hd : Disjoint W X)
    (he : E ⊆ W) (hb : Disjoint B T) (hy : B ∪ T ⊆ W) (he' : Disjoint E (B ∪ T)) :
    let D := W \ (B ∪ T)
    R ∅ W - R ∅ D + (R ∅ (D ∪ X) - R ∅ (W ∪ X)) ≤
      (R ∅ W - R ∅ (W \ E) + (R ∅ (W \ E ∪ X) - R ∅ (W ∪ X))) +
      (info R E B (((W ∪ X) \ E) \ (B ∪ T)) + info R E T (Λ \ W)) := by
  let U := Λ \ (W ∪ X)
  let H := W \ (B ∪ T ∪ E)
  have h₁ : E ⊆ Λ := by grind
  have h₂ : H ⊆ Λ \ E := by unfold H; grind
  have h₃ : U ⊆ Λ \ E := by unfold U; grind
  have h₄ : B ∪ T ⊆ Λ \ E := by grind [Finset.disjoint_left]
  have h₅ : Disjoint (B ∪ T) (H ∪ U) := by unfold H U; grind [Finset.disjoint_left]
  have h₆ : Disjoint H U := by unfold H U; grind [Finset.disjoint_left]
  have hm := compare h h₁ h₂ h₃ h₄ h₅ h₆
  have hi := separate h h₁ h₂ h₃ h₄ h₅ hb
  have hs := h.submodular E h₁
  have hb' := hs.cmi_mono_right (B := ∅)
    (show (Λ \ E) \ (B ∪ T ∪ U) ⊆ ((W ∪ X) \ E) \ (B ∪ T) by unfold U; grind)
    (show B ∩ (((W ∪ X) \ E) \ (B ∪ T)) ⊆ ∅ by grind)
  rw [show (Λ \ E) \ (B ∪ T ∪ H) = Λ \ W by unfold H; grind] at hi
  refine (charge h hu hd (show W \ (B ∪ T) ⊆ W from sdiff_subset)).symm.le.trans ?_
  have eq : H ∪ E = W \ (B ∪ T) := by unfold H; grind [Finset.disjoint_left]
  have eq' : B ∪ T ∪ H = W \ E := by unfold H; grind [Finset.disjoint_left]
  rw [eq,eq'] at hm
  rw [show W \ (W \ (B ∪ T)) = B ∪ T by grind]
  refine hm.trans (add_le_add ?_ (hi.trans (add_le_add hb' le_rfl)))
  have ht := charge h hu hd (show W \ E ⊆ W from sdiff_subset)
  rw [show W \ (W \ E) = E by grind] at ht
  exact ht.le

end Finite

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening
end
