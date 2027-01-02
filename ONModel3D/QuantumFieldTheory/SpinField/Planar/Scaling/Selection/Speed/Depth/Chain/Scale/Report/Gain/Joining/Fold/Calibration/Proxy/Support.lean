module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Scale

/-! Fix the least finite support of a cylinder test independently of both trial volumes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy

open Finset
open Reflect.Readout (Reads)
open scoped Classical

variable {A : Type} {f : Test A} {S V : Finset Site}

theorem restrict (hS : Reads S f) (hV : Reads V f) : Reads (S ∩ V) f := by
  refine ⟨?_,hS.pos,hS.unit⟩
  intro x y he
  let z := fun i => if i ∈ S then x i else y i
  have hx : f x = f z := hS.support fun i hi => (ite_eq_left (show i ∈ S from hi)).symm
  refine hx.trans (hV.support ?_)
  intro i hi
  by_cases hs : i ∈ S
  · exact (ite_eq_left hs).trans (he i (mem_inter.mpr ⟨hs,hi⟩))
  exact ite_eq_right hs

theorem minimal (h : ∃ S, Reads S f) :
    ∃ S, Reads S f ∧ ∀ V, Reads V f → S ⊆ V := by
  have hn : ∃ n : ℕ, ∃ S, Reads S f ∧ S.card = n := by
    obtain ⟨S,hS⟩ := h
    exact ⟨S.card,S,hS,rfl⟩
  obtain ⟨S,hS,hc⟩ := Nat.find_spec hn
  refine ⟨S,hS,fun V hV => ?_⟩
  have hle := Nat.find_min' hn ⟨S ∩ V,restrict hS hV,rfl⟩
  have he := eq_of_subset_of_card_le (inter_subset_left : S ∩ V ⊆ S) (hc.le.trans hle)
  exact (show S ⊆ S ∩ V from he.symm.le).trans inter_subset_right

def least (f : Test A) : Finset Site :=
  if h : ∃ S, Reads S f then (minimal h).choose else ∅

theorem least_reads (h : Reads V f) : Reads (least f) f := by
  have hv : ∃ S, Reads S f := ⟨V,h⟩
  rw [least,dite_eq_left hv]
  exact (minimal hv).choose_spec.1

theorem least_subset (h : Reads V f) : least f ⊆ V := by
  have hv : ∃ S, Reads S f := ⟨V,h⟩
  rw [least,dite_eq_left hv]
  exact (minimal hv).choose_spec.2 V h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy
end
