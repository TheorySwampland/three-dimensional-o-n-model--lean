module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Resolve a nested pair directly at the terminal scale and compare consecutive finer cuts. -/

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

open Refined.Boundary (multiplier factor)

theorem Joint.compare [TopologicalSpace.SeparableSpace H] (h : State G x s)
    (ha : a ≤ 2*b) (hb : b ≤ 2*a) (hr : 0 ≤ r)
    (he : F ⊆ E) (hw : E \ F ⊆ W) (hg : Away W F E a) (hg' : Away W F E b)
    (hc : Bound P x G.vacuum (envelope κ) (W ∩ F) a b r)
    (hc' : Bound P x G.vacuum (envelope κ) (W ∩ E) a b r)
    (hl : ShortAt (frontier (W ∩ F)) (min a b) C)
    (hl' : ShortAt (frontier (W ∩ E)) (min a b) C)
    (hu : Joint P x G.vacuum κ a W F E u v) (hv : Joint P x G.vacuum κ b W F E g k) :
    |(v-u)-(k-g)| * min a b ≤ 2 * C * multiplier 40 40 * r := by
  obtain ⟨y,z,hy,hz,h₁⟩ := hu.clip he hw hg
  obtain ⟨y',z',hy',hz',h₂⟩ := hv.clip he hw hg'
  have h₃ := adjacent h ha hb hr hc hl hy hy'
  have h₄ := adjacent h ha hb hr hc' hl' hz hz'
  have hp : 0 ≤ min a b := by
    obtain ⟨_,_,_,_,_,m,_⟩ := hu
    obtain ⟨_,_,_,_,_,n,_⟩ := hv
    exact le_min m.step.le n.step.le
  rw [h₁,h₂,add_sub_add_right_eq_sub,show z-y-(z'-y') = z-z'-(y-y') by ring]
  exact (mul_le_mul_of_nonneg_right (abs_sub _ _) hp).trans (by linarith only [h₃,h₄])

theorem Joint.bound {p : ℂ} (m : Joint M x Ω κ a W F E u v)
    (he : F ⊆ E) (hw : E \ F ⊆ W) (hg : Away W F E a)
    (hi : W ⊆ closedBall p (20*a)) (hb : 0 ≤ b)
    (hc : Four W F E (fun U => Bound M x Ω (envelope κ) U (2*a) a b)) :
    |2 * (v-u) - offset M x Ω (envelope κ) W F E| ≤ 4 * factor 40 * b := by
  obtain ⟨_,_,_,_,_,t,w,d,e,rfl,rfl⟩ := m
  exact coarse_bound t.toMesh t.supported d e w he hw hg t.radial hi hb hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
