module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Record
import Mathlib.Tactic.Positivity

/-! A signed family consists of complete congruent half-lines, one limiting origin uniformly in time, and the reference tail outside the retained physical window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Lag
open Lag.Ordinary (Encodes Light)
open Period (Stacked Parallel)
open Resolve (Both branch pair pair_bound)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {X E V F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k C : ℕ}
    {D H : ℤ → Family ℕ X E} {p : Family ℕ X E}

open Meet.Trajectory (Growth Mild)
variable {o : E} {z : V} {b : Family ℕ X V} {K : ℤ → Family ℕ X V}

/-- Uniformity concerns only the constant coefficient. The other orders have arbitrary small exponential loss. -/
structure State (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X)
    (D : ℤ → Family ℕ X E) (p : Family ℕ X E) (o : E) : Prop where
  paired : Paired l w v D (fun _ => p)
  tail : Tail D p
  limit : Tendsto (fun z : ℕ × ℤ => origin (D z.2 z.1)) (l ×ˢ ⊤) (𝓝 o)
  base : Tendsto (fun s => origin (p s)) l (𝓝 o)
  bounded : BoundedCoeff l p

theorem all_iff {P : ℕ → ℤ → Prop} :
    (∀ᶠ z : ℕ × ℤ in l ×ˢ ⊤, P z.1 z.2) ↔ ∀ᶠ s in l, ∀ j, P s j := by
  constructor
  · intro h
    obtain ⟨d,hd,t,ht,hh⟩ := eventually_prod_iff.mp h
    exact hd.mono fun _ hs j => hh hs (eventually_top.mp ht j)
  intro h
  have ht : Tendsto (Prod.fst : ℕ × ℤ → ℕ) (l ×ˢ ⊤) l := tendsto_fst
  exact (ht.eventually h).mono fun z hz => hz _

theorem State.shift (h : State l w v D p o) (hw : PositiveScale l w) (j : ℤ) :
    State l w v (fun i => D (j+i)) p o := by
  refine ⟨h.paired.shift hw j,?_,?_,h.base,h.bounded⟩
  · intro s
    obtain ⟨m,hm⟩ := h.tail s
    exact ⟨m+j.natAbs,fun i hi => hm _ (by omega)⟩
  intro U hU
  have hh : ∀ᶠ z : ℕ × ℤ in l ×ˢ ⊤, origin (D z.2 z.1) ∈ U := h.limit hU
  exact (all_iff (P := fun s i => origin (D (j+i) s) ∈ U)).mpr
    (((all_iff (P := fun s i => origin (D i s) ∈ U)).mp hh).mono fun s hs i => hs (j+i))

theorem State.fixed [CompleteSpace E] (hw : PositiveScale l w)
    (hp : BoundedCoeff l p) (ho : Tendsto (fun s => origin (p s)) l (𝓝 o)) :
    State l w v (fun _ => p) p o :=
  ⟨Paired.fixed hw hp,fun _ => ⟨0,fun _ _ => rfl⟩,ho.comp tendsto_fst,ho,hp⟩

theorem State.add (h : State l w v D p o) {q : Family ℕ X E} {y : E}
    (h' : State l w v H q y) :
    State l w v (D+H) (p+q) (o+y) := by
  refine ⟨h.paired.add h'.paired,?_,h.limit.add h'.limit,h.base.add h'.base,
    bounded_add h.bounded h'.bounded⟩
  intro s
  obtain ⟨m,hm⟩ := h.tail s
  obtain ⟨n,hn⟩ := h'.tail s
  exact ⟨max m n,fun i hi => congrArg₂ (· + ·) (hm i (le_trans (le_max_left ..) hi))
    (hn i (le_trans (le_max_right ..) hi))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
