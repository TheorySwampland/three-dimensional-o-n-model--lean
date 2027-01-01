module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Atom
import Mathlib.Tactic.Linarith

/-! Choose measurements on any fixture for the paired states,
including on a joined mesh used for comparing two measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Refined.Blend (Growth fee)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x : H} {U : Motion H} {F : H → ℝ} {L : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {S N A B : Finset ι} {f : Finset ι → ℝ} {test : ι → ι → Prop} {C : ℝ}

open Set Metric
variable {W : Set ℂ → VonNeumannAlgebra H} {V E T : Set ℂ} {d κ a : ℝ}
    {D : ι → Set ℂ} {i j : Finset ι} {Z : Finset (Finset ι)}
    {l : Finset (Finset ι) → ℝ}

open Refined.Refinement (Ignores)
variable [TopologicalSpace.SeparableSpace H] {u : Cyclic L Ω} {v : Cyclic L.commutant Ω}
    {z y : H}

theorem make (h : Cell.Chart W V D) (p : Parity.Bounded (algebra W V D) Ω)
    (ha : Circles (frontier V)) (hc : ∀ i, Circles (frontier (D i))) (he : Resolves V D E)
    (hd : 0 < d) (hf : Cell.Fine (tile V D) (d/4)) (g : Read.Dyadic.Detects W Ω)
    (hl : ∀ c ∈ E, W (ball c (2*d)) ≤ L) (hi : W E ≤ L)
    (hx : ‖x‖ = 1) (hp : Quarter.Pairs u v x z 1) :
    ∃ f, Restricted (algebra W V D) x Ω (Cell.apart (tile V D) (3*d)) (index V D E) f ∧
      Ignores (index V D E) f := by
  have ht : Cell.Fine (tile V D) d := fun i z hz w hw =>
    (hf i z hz w hw).trans (by linarith only [hd])
  have hΩ := p.vacuum.unit
  have hv : Quarter.Pairs u v Ω Ω 1 := fun Y hy => by
    rw [Complex.ofReal_one,one_mul]
    exact Quarter.vacuum_pair u v hy
  obtain ⟨f,t⟩ := Restricted.exists_of_finite p (ht.separation hd) hx
    (atom h ha hc he hd hf g hl hi hΩ hx hp) (atom h ha hc he hd hf g hl hi hΩ hΩ hv)
  exact ⟨_,t.trim,Refinement.ignores_restrict _ _⟩

theorem measure (m : Cap.Partition W y Ω κ a D l) (he : Resolves (envelope κ) D E)
    (ht : Resolves (envelope κ) D T) (hw : Margin E T a) (g : Read.Dyadic.Detects W Ω)
    (hl : ∀ c ∈ T, W (ball c (2*(a/8))) ≤ L) (hi : W T ≤ L)
    (hx : ‖x‖ = 1) (hp : Quarter.Pairs u v x z 1) :
    ∃ f, Window.Measurement W x Ω κ a E T D f := by
  obtain ⟨f,hf,hf'⟩ := make m.chart m.tested.base (Circles.ball 0 (Cell.chart_pos m.ratio))
    m.circles ht (by linarith only [m.step] : 0 < a/8) m.small_tiles g hl hi hx hp
  exact ⟨f,⟨m.chart,m.ratio,m.step,m.small,m.fine,m.radial,he,ht,hw,hf,hf'⟩,m.circles,m.small_tiles⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match
end
