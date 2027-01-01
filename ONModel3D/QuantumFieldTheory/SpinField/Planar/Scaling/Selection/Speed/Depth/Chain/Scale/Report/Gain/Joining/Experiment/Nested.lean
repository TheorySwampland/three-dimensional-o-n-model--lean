module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Boxes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Slot

/-! Descend from any tested level to the common flat part of the finest
chart. The required radius increases by one full child block at each step. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {u : ι → Sample A m}
    {K : ι → ℕ → Site → Word A m → Law A}

open Recovery.Layer.Band.Tree (child child_mem index_iff)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_tile)
variable {C H₀ j : ℕ} {a : Sample A m} {c : Profile ν r κ η a.depth}

theorem reach_add (m i j C : ℕ) : reach m (i+j) C = reach m i (reach m j C) := by
  induction j generalizing C with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,reach,ih,reach]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Placed.nested {L : Layout m} {P : Sensor A 0 k}
    (v : Rows L A) (h : ∀ z ∈ box (reach m H₀ C), Placed v H P 0 z)
    (hr : ∀ i z, L.Regular i z)
    (hj : j ≤ H₀) (hv : ∀ i < j, ∀ z, v.rule i z = H)
    (z : Site) (hz : z ∈ box (reach m (H₀-j) C)) :
    Placed v H P j z := by
  induction j generalizing z with
  | zero => exact h z hz
  | succ j ih =>
    refine .parent (hv j (by omega) z) (hr (j+1) z j rfl) ?_
    intro d
    refine ih (by omega) (fun i hi => hv i (by omega)) _ ?_
    rw [show H₀-j = H₀-(j+1)+1 by omega,Layout.reach_succ,← index_iff,
      mem_tile.mp (child_mem m z d)]
    exact hz

theorem reach_enlarges (m k n : ℕ) : n ≤ reach m k n := by
  induction k generalizing n with
  | zero => exact le_rfl
  | succ k ih =>
    refine le_trans ?_ (ih (combine n m))
    exact (Nat.le_mul_of_pos_right _ (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)).trans
      (Nat.le_add_right _ _)

theorem Layout.Area.contains_level {L : Layout m} {n : ℕ} {z : Site} (h : L.Area n N)
    (hj : j ≤ n) (hz : z ∈ box (reach m (n-j) N)) : (j,z) ∈ L.nodes := by
  induction n generalizing N with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact h.root hz
  | succ n ih =>
    by_cases he : j = n+1
    · subst j
      rw [Nat.sub_self,reach] at hz
      exact h.root hz
    refine ih h.2 (by omega) ?_
    rwa [show n+1-j = n-j+1 by omega,reach] at hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
