module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Compare
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A single telescoping argument for two adjacent restart depths.
Both initial meshes need only have the same magnetic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open Reference Terminal MeasureTheory Filter
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type} {l : Filter ι} [l.NeBot] {p : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {c d : ι → Site} {M L : ι → ℕ}
    {P : ∀ i, Recovery.Letter.Sensor A (c i) (M i)}
    {Q : ∀ i, Recovery.Letter.Sensor A (d i) (L i)}
    {r : ℕ} {K : Channel (width r) A} (hc : Mixing.Interior K)

theorem Samples.converge (hp : Samples l ν P p) (hq : Samples l ν Q p)
    {δ : ℕ → ℝ} (hs : Summable δ)
    (h : ∀ n i, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in l,
      (∫ σ, distance (Tree.iterate (rule hc) (P s) (n+1)).output
        (Tree.iterate (rule hc) (Q s) n).output i σ ∂ν.toMeasure) ≤ δ n + ε) :
    ∃ T : Table A, ∀ V x,
      Tendsto (fun n => entries (K.push^[n] p) V x) atTop (𝓝 (T V x)) := by
  apply extend (u := fun n => K.push^[n] p)
  intro N v
  let f := fun n => entries (K.push^[n+1] p) (box N) v
  have ha : CauchySeq f := by
    refine cauchySeq_of_dist_le_of_summable (fun n => (box N).card * δ n) ?_
      (hs.mul_left _)
    intro n
    rw [dist_comm,Real.dist_eq]
    exact (hp.iterate hc (n+1)).compare (hq.iterate hc n) (h n) v
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete ha
  exact ⟨x,(tendsto_add_atTop_iff_nat 1).mp hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
