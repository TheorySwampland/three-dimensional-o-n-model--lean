module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Splice

/-! Assemble the piecewise raw sensors on the same spin configuration and
verify their support and measurability at every coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

open Recovery.Layer.Band.Tree (child push)
variable {z : Site}

open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile tile)
open Recovery.Layer.Band.Tree (child_mem)
open Layout (forest)

namespace Pixels

variable {ℓ : ℕ} {Z : Finset Site} {g : Site → Site}

namespace Patch

variable (q : Patch A g Z N ℓ) (P : Sensor A 0 ℓ) (σ₀ : SpinConfiguration 2)

omit [Nonempty A] in
private theorem same {a b : Law A} (h : ∀ y, a.mass y = b.mass y) : a = b := by
  rcases a with ⟨x,_,_⟩
  rcases b with ⟨y,_,_⟩
  have he : x = y := funext h
  subst y
  rfl

def graft : Pixels A where
  pins := q.pins
  disjoint := q.separated
  law := q.readout P σ₀
  measurable i x := by
    by_cases h : g i ∈ box N
    · simp only [readout,dite_eq_left h]
      exact P.measurable _ _
    by_cases k : g i ∈ Z
    · simp only [readout,dite_eq_right h,dite_eq_left k]
      exact q.measurable _ _ _ _
    simp only [readout,dite_eq_right h,dite_eq_right k]
    exact measurable_const
  support i σ τ he := by
    by_cases h : g i ∈ box N
    · simp only [readout,pins,dite_eq_left h] at he ⊢
      exact same (fun y => P.support i y he)
    by_cases k : g i ∈ Z
    · simp only [readout,pins,dite_eq_right h,dite_eq_left k] at he ⊢
      exact q.support _ _ _ _ _ he
    simp only [readout,dite_eq_right h,dite_eq_right k]

omit [Nonempty A] in
theorem inside (i : Site) (hi : g i ∈ box N) :
    (q.graft P σ₀).pins i = tile 0 ℓ i ∧ ∀ σ, (q.graft P σ₀).law i σ = P.read σ i :=
  ⟨dite_eq_left hi,fun _ => dite_eq_left hi⟩

omit [Nonempty A] in
theorem outside (i : Site) (hi : g i ∈ Z) (hn : g i ∉ box N) (σ : SpinConfiguration 2) :
    (q.graft P σ₀).law i σ = q.law i hi hn σ := by
  simp only [graft,readout,dite_eq_right hn,dite_eq_left hi]

end Patch
end Pixels

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
