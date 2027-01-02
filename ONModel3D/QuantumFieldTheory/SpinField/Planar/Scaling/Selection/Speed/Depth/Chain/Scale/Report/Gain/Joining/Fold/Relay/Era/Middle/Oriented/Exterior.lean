module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Double.Window

/-! Keep both oriented marks at one observation time with the original normalization. Increasing the exterior price leaves the channel, test height, and error unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented

open Critical Filter Network Reference TreeJet WordJet
open Network.Flow.Mark (Book)
open Survey (Index)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k C B M : ℕ} {U : ℤ → Reference.Expansion ℕ A X} {K : Channel (width m) A}
    {mark : Fin 2 → A → ℝ} {F : Flow.Frame κ} {b : Book κ} {α σ W G G' δ H : ℝ}
    {hb : Baseline U s (-(j:ℤ))}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def Exterior (K : Channel (width m) A) (mark : Fin 2 → A → ℝ)
    (hb : Baseline U s (-(j:ℤ))) (F : Flow.Frame κ) (b : Book κ)
    (α : ℝ) (B C k M : ℕ) (σ W G δ H : ℝ) : Prop :=
  ∀ t : F.Tone, F.size t ≤ B*W → ∀ x : X, ‖x‖ ≤ 1 →
    ∀ u, Ready α t j u →
    let p := Contact.marks b t j u
    let S := Relay.Layout.domain m (C*j)
    ∀ i : Index p, let a := p.get i
    ∀ z : Site, ‖z-a.1‖ = (a.2.1:ℝ) → ∀ ha : a.1 ∈ S, ∀ hz : z ∈ S,
    ∀ c : Site, a.2.1 * exp (-σ*W) ≤ ‖c-a.1‖ →
      a.2.1 * exp (-σ*W) ≤ ‖c-z‖ →
    ∀ r : ℕ, 4*(r:ℝ) ≤ ‖c-a.1‖ → 4*(r:ℝ) ≤ ‖c-z‖ →
      Lag.Puncture.Middle.Double.Pair hb K mark x a z ha hz c r k C M
        (exp (G*W+δ*j)) H

theorem increase (h : Exterior K mark hb F b α B C k M σ W G δ H)
    (hW : 0 ≤ W) (hG : G ≤ G') : Exterior K mark hb F b α B C k M σ W G' δ H := by
  refine fun t ht x hx u hu i z he ha hz c h₁ h₂ r h₃ h₄ => ?_
  obtain ⟨I,hI,T,f,hT,hf,hy⟩ := h t ht x hx u hu i z he ha hz c h₁ h₂ r h₃ h₄
  refine ⟨I,hI,T,f,hT,fun i => (hf i).trans ?_,hy⟩
  exact Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_right hG hW) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
