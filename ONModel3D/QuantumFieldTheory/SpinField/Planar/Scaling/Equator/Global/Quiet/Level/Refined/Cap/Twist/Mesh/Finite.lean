module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Overlay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Spaced
import Mathlib.Tactic.Linarith

/-! A single primitive for all clipped prefixes, under an exterior
preparation. For the transverse atom test only small disks centered
inside the chart have to commute with the preparation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh

open Set Metric
open Refined.Cell (tile tile_mem code code_mem algebra Resolves Fine)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {V E : Set ℂ} {r b q p u t c : ℝ} {N k n j : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}

open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open Refined.Transverse (pack_single)
open scoped ENNReal

theorem atoms (h : Cell.Chart M V D) (ha : Circles (frontier V))
    (hc : ∀ i, Circles (frontier (D i))) (hr : 0 < r)
    (hf : Fine (tile V D) (r/4)) (hx : ‖x‖ = 1) (u : Window.Atoms M x V r) :
    Valuation.Finite (Cell.apart (tile V D) r) (fun _ => True) (algebra M V D) x := by
  refine ⟨fun _ _ => trivial,?_⟩
  intro U i j ht
  rcases (tile V D i).eq_empty_or_nonempty with he|⟨c,hh⟩
  · have hl : algebra M V D {i} = algebra M V D ∅ := by
      rw [algebra,pack_single,he,algebra]
      simp [Cell.pack]
    rw [Valuation.observed,hl,← Valuation.observed,h.partition.empty hx ht.right]
    exact ENNReal.zero_ne_top
  obtain ⟨N,hn,hg⟩ := Transverse.geometry h ha hc hr hf ht hh
  rw [Valuation.observed,h.partition.union,← hn]
  have hm (l : Finset ι) : algebra M V D {l} = M (tile V D l) := by rw [algebra,pack_single]
  rw [hm,hm]
  exact u c hh.1 N _ _ hg

variable [TopologicalSpace.SeparableSpace H]

theorem tested (h : Cell.Chart M V D) (hn : V.Nonempty)
    (ha : Circles (frontier V)) (hc : ∀ i, Circles (frontier (D i)))
    (hw : ∀ A, IsOpen A → Set.Nonempty A → Cyclic (M A) Ω)
    (hv : Read.Dyadic.Detects M Ω) (hΩ : ‖Ω‖ = 1)
    (hr : 0 < r) (hf : Fine (tile V D) (r/4))
    (Y : H →L[ℂ] H) (hy : ∀ z ∈ V, Y ∈ (M (ball z (2*r))).commutant)
    (hx : ‖Y Ω‖ = 1) :
    ∃ f, Parity.Tested (algebra M V D) (Y Ω) Ω (Cell.apart (tile V D) (3*r)) f := by
  have hh : Fine (tile V D) r := fun i z hz w hw =>
    (hf i z hz w hw).trans (by linarith only [hr])
  have ht : Window.Atoms M Ω V r := by
    simpa using Window.prepared hv hr (E := V) (Y := 1) (fun _ _ => one_mem _) (by simpa using hΩ)
  exact Parity.exists_tested (h.measured hΩ hn hw) (hh.separation hr) hx
    (atoms h ha hc hr hf hx (Window.prepared hv hr hy hx)) (atoms h ha hc hr hf hΩ ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh
end
