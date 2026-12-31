module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Display
import Mathlib.Tactic.Linarith

/-! A physical mesh admits readings on a restricted family of
cuts for every prepared vector. Fitting to two meshes together
then gives the comparison estimate directly. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Set Metric
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores ignores_restrict joined combined joined_fine)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {E T V : Set ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x y Ω : H} {s a b r u C : ℝ}
    {f : Finset (Finset ι) → ℝ} {g : Finset (Finset κ) → ℝ}

structure Measurement (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (u a : ℝ)
    (E T : Set ℂ) (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ) : Prop extends Panel M x Ω u a E T D f where
  circles : ∀ i, Circles (frontier (D i))
  tiles : Fine (tile (envelope u) D) (a/8/4)

variable [TopologicalSpace.SeparableSpace H]

theorem make (c : Cell.Chart M V D) (h : Parity.Bounded (algebra M V D) Ω)
    (hc : Circles (frontier V)) (hd : ∀ i, Circles (frontier (D i)))
    (ht : Resolves V D T) (hr : 0 < r) (hf : Fine (tile V D) (r/4)) (hx : ‖x‖ = 1)
    (ha : Atoms M x T r) (hv : Atoms M Ω T r) :
    ∃ g, Restricted (algebra M V D) x Ω (Cell.apart (tile V D) (3*r)) (index V D T) g ∧
      Ignores (index V D T) g := by
  have hh : Fine (tile V D) r := fun i z hz w hw =>
    (hf i z hz w hw).trans (by linarith only [hr])
  obtain ⟨f,t⟩ := Restricted.exists_of_finite h (hh.separation hr) hx
    (finite c hc hd ht hr hf hx ha) (finite c hc hd ht hr hf h.vacuum.unit hv)
  exact ⟨_,t.trim,ignores_restrict _ _⟩

theorem fit (m : Cap.Partition M y Ω u a D f) (he : Resolves (envelope u) D E)
    (ht : Resolves (envelope u) D T) (hw : Margin E T a) (hx : ‖x‖ = 1)
    (ha : Atoms M x T (a/8)) (hv : Atoms M Ω T (a/8)) :
    ∃ g, Measurement M x Ω u a E T D g := by
  obtain ⟨g,hg,hi⟩ := make m.chart m.tested.base (Circles.ball 0 (Cell.chart_pos m.ratio))
    m.circles ht (by linarith only [m.step] : 0 < a/8) m.small_tiles hx ha hv
  exact ⟨g,⟨m.chart,m.ratio,m.step,m.small,m.fine,m.radial,he,ht,hw,hg,hi⟩,m.circles,m.small_tiles⟩

local notation "P" => placed (planeNet G.net) s

theorem price (h : State G y s) (m : Measurement P x G.vacuum u a E T D f)
    (n : Measurement P x G.vacuum u b E T L g)
    (hm : Atoms P x T (min (a/8) (b/8)))
    (ha : a ≤ 2*b) (hb : b ≤ 2*a) (hl : Refinement.Length E C) (hr : 0 ≤ r)
    (hc : Rate P x G.vacuum (envelope u) E T a b r) :
    |read u a E D f - read u b E L g| * min a b ≤ C * Boundary.multiplier 40 40 * r := by
  have c := joined m.chart n.chart
  have hd : Refinement.Extends P (envelope u) D (Sum.elim D L) Sum.inl := ⟨m.chart,c,fun _ => rfl⟩
  have hn := Cell.chart_pos m.ratio
  have ht := c.actual m.tested.base.vacuum.unit ⟨0,mem_ball_self hn⟩ h.scale h.net h.circles
  have hp : 0 < min (a/8) (b/8) := lt_min (by linarith only [m.step]) (by linarith only [n.step])
  obtain ⟨l,h₁,h₂⟩ := make c ht (Circles.ball 0 hn) (combined m.circles n.circles) (hd.resolves m.belt)
    hp (joined_fine m.chart n.chart m.tiles n.tiles) m.tested.unit hm
    (detected (Reading.Detects.placed h.vacuum h.scale) T hp)
  exact compare m.toPanel n.toPanel ha hb hl hr hc h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
