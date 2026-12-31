module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Sample

/-! An adjacent comparison needs a boundary cover only at the actual resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric Filter
open Refined.Surface (Sample State)
open Refined.Reading (Ordinary Mesh value)
open Refined.Cell (envelope Resolves)
open Refined.Section (Bound)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Classical Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {F E W : Set ℂ} {κ a b r s C : ℝ} {u v g k : ℝ}

local notation "P" => placed (planeNet G.net) s

open Refined.Refinement (Extends joined mem_live)
open Refined.Cell (tile anchor anchor_mem)
open Refined.Boundary (multiplier)

theorem adjacent [TopologicalSpace.SeparableSpace H] (h : State G x s)
    (ha : a ≤ 2*b) (hb : b ≤ 2*a) (hr : 0 ≤ r)
    (hc : Bound P x G.vacuum (envelope κ) E a b r)
    (hl : ShortAt (frontier E) (min a b) C)
    (hu : Sample P x G.vacuum κ a E u) (hv : Sample P x G.vacuum κ b E v) :
    |u-v| * min a b ≤ C * multiplier 40 40 * r := by
  obtain ⟨ι,_,_,D,f,m,hd,hr₁,hm,h₁,rfl⟩ := hu
  obtain ⟨γ,_,_,F,g,n,he,hr₂,hn,h₂,rfl⟩ := hv
  have hp := hc.rates m n h₁ hr₁ hr₂
  obtain ⟨l,h₃,h₄,h₅⟩ := Refinement.actual h.net h.circles h.scale m n hd he hm hn h.actual h.vacuum
  have c := joined m.chart n.chart
  have d : Extends P (envelope κ) D (Sum.elim D F) Sum.inl := ⟨m.chart,c,fun _ => rfl⟩
  have e : Extends P (envelope κ) F (Sum.elim D F) Sum.inr := ⟨n.chart,c,fun _ => rfl⟩
  have p := Boundary.position d m.ratio m.step m.fine
  have q := Boundary.position e n.ratio n.step n.fine
  obtain ⟨K,hk,hk'⟩ := hl
  obtain ⟨hp',hq'⟩ := hp l h₃ h₄
  exact Refinement.price _ _ _ _ p q ha hb h₁.opened _
    (fun _ hi => (d.resolves h₁).mem (anchor_mem (mem_live.mp hi))) hk hk' h₄ hr
    hp' hq' (h₅ E h₁ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
