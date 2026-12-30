module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Stop
public import Mathlib.Data.Finset.Powerset

/-! After exposing enough large errors one can keep
as many of them on a single sample as there are leaves. This
predetermines the possible single-sample events. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep

open Finset Function
open scoped Classical

variable {T : Type} {s : State T} {i : T} {θ : ℝ} {W : State T → ℝ}

variable {C : Finset (Witness T)} {K : ℕ} {ok : Finset T → Prop}

def Witness.options (w : Witness T) (ok : Finset T → Prop) : Finset (Finset T) :=
  (powersetCard w.tips w.high).filter ok

def choices (C : Finset (Witness T)) (ok : Finset T → Prop) :=
  C.biUnion fun w => w.options ok

theorem mem_choices {S : Finset T} :
    S ∈ choices C ok ↔ ∃ w ∈ C, (S ⊆ w.high ∧ S.card = w.tips) ∧ ok S := by
  simp only [choices,mem_biUnion,Witness.options,mem_filter,mem_powersetCard]

def Covered (C : Finset (Witness T)) (K : ℕ) (ok : Finset T → Prop) (s : State T) : Prop :=
  ∃ w ∈ C, w.Found K s ∧
    ∀ S ⊆ w.high, S.card = w.tips → (∀ i ∈ S, s i = .hit) → ok S

def charge (C : Finset (Witness T)) (K : ℕ) (θ : ℝ) (s : State T) : ℝ :=
  ∑ w ∈ C, w.charge K θ s

theorem charge_control (hθ : 0 ≤ θ) (C : Finset (Witness T)) (K : ℕ) :
    Control θ (charge C K θ) :=
  Control.sum (W := fun w : Witness T => w.charge K θ) fun w _ => w.control K hθ

private theorem split {H U V : Finset T} {n : ℕ} (ht : 2*n < H.card)
    (h : ∀ i ∈ H, i ∈ U ∨ i ∈ V) :
    ∃ S ⊆ H, S.card = n ∧ (S ⊆ U ∨ S ⊆ V) := by
  have hs : H ⊆ (H ∩ U) ∪ (H ∩ V) := fun i hi =>
    mem_union.mpr ((h i hi).imp (fun hu => mem_inter.mpr ⟨hi,hu⟩)
      (fun hv => mem_inter.mpr ⟨hi,hv⟩))
  have hn := (card_le_card hs).trans (card_union_le _ _)
  by_cases hu : n ≤ (H ∩ U).card
  · obtain ⟨S,hS,he⟩ := exists_subset_card_eq hu
    exact ⟨S,hS.trans inter_subset_left,he,.inl (hS.trans inter_subset_right)⟩
  obtain ⟨S,hS,he⟩ := exists_subset_card_eq (by omega : n ≤ (H ∩ V).card)
  exact ⟨S,hS.trans inter_subset_left,he,.inr (hS.trans inter_subset_right)⟩

theorem Covered.secures (h : Covered C K ok s) (hθ : 0 ≤ θ) :
    Secures (choices C ok) (charge C K θ) s := by
  rcases le_or_gt 1 (charge C K θ s) with hp|hp
  · exact Or.inl hp
  right
  obtain ⟨w,hw,hf,ha⟩ := h
  have hx : w.charge K θ s < 1 :=
    lt_of_le_of_lt (single_le_sum (f := fun w : Witness T => w.charge K θ s)
      (fun w _ => (w.control K hθ).nonneg s) hw) hp
  intro U V hv
  obtain ⟨S,hs,he,hu⟩ := split (U := U) (V := V) (w.exposed_count K hθ hf hx)
    (fun i hi => hv i (mem_filter.mp hi).2)
  have hm : S ⊆ w.high := hs.trans (filter_subset _ _)
  exact ⟨S,mem_choices.mpr ⟨w,hw,⟨hm,he⟩,ha S hm he (fun _ hi => (mem_filter.mp (hs hi)).2)⟩,hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
