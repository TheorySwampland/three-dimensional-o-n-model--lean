module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Localize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Sample

/-! Joint readings resolve both regions and the clipping disk in one supported primitive. -/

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

def Joint (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ a : ℝ)
    (W F E : Set ℂ) (u v : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : ι → Set ℂ)
      (f : Finset (Finset ι) → ℝ),
    Cap.Partition M x Ω κ a D f ∧ Resolves (envelope κ) D W ∧
      Resolves (envelope κ) D F ∧ Resolves (envelope κ) D E ∧
      Reading.value M x Ω κ a D f F = u ∧ Reading.value M x Ω κ a D f E = v

theorem Joint.samples (h : Joint M x Ω κ a W F E u v) :
    Sample M x Ω κ a F u ∧ Sample M x Ω κ a E v := by
  obtain ⟨_,_,_,_,_,m,_,d,e,rfl,rfl⟩ := h
  exact ⟨m.sample d,m.sample e⟩

theorem Joint.clip (h : Joint M x Ω κ a W F E u v)
    (he : F ⊆ E) (hw : E \ F ⊆ W) (hg : Away W F E a) :
    ∃ y z : ℝ, Sample M x Ω κ a (W ∩ F) y ∧ Sample M x Ω κ a (W ∩ E) z ∧
      v-u = z-y + difference M x Ω (envelope κ) W F E := by
  obtain ⟨_,_,_,_,_,m,w,d,e,rfl,rfl⟩ := h
  exact ⟨_,_,m.sample (w.inter d),m.sample (w.inter e),
    localize m.toMesh m.supported d e w he hw hg⟩

theorem joint [TopologicalSpace.SeparableSpace H] (h : State G x s)
    (hΩ : ‖G.vacuum‖ = 1) (hk : κ ∈ Ioo (1:ℝ) 2) (hx : ‖x‖ = 1)
    (ho : Ordinary P x G.vacuum κ) (w : Cap.Window κ W)
    (d : Cap.Window κ F) (e : Cap.Window κ E) (ha : 0 < a) (hb : 24*a ≤ 1) :
    ∃ u v, Joint P x G.vacuum κ a W F E u v := by
  let D : Option Bool → Set ℂ
    | none => W
    | some true => F
    | some false => E
  have hd : ∀ i, Cap.Window κ (D i) := by
    rintro (_|(_|_))
    · exact w
    · exact e
    exact d
  have hw := h.net.placed h.scale
  have c : Cell.Chart P (envelope κ) D :=
    ⟨hw,isOpen_ball,isBounded_ball,fun i => (hd i).open_set,fun i => (hd i).inside,
      fun i => (hd i).circles.seam hw isClosed_frontier⟩
  obtain ⟨K,t,m⟩ := Cap.build h hΩ hk hx ho ha hb c (fun i => (hd i).circles)
  exact ⟨_,_,_,_,_,_,_,m,m.chart.resolves (.inr none),m.chart.resolves (.inr (some true)),
    m.chart.resolves (.inr (some false)),rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
