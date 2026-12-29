module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Event

/-! The finite row and exterior observations read directly from the spins.
Their distribution gives the exact square-root wave matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory Matrix StatisticalMechanics UniqueCFT.Entropy
open Recovery.Block.Variation (cell)
open Plane (Bit)
open Plane.Bridge (Config)
open Channel

local notation "Pattern" => UniqueCFT.Entropy.Pattern

def observe (s : Finset Bit) (σ : Config) : Pattern s := readPattern s (Plane.word σ)

def rows (s t S T : Finset Bit) (σ : Config) : Label.Plane.Row s t S T :=
  ((observe s σ,observe (S \ s) σ),(observe t σ,observe (T \ t) σ))

theorem measurable_observe (s : Finset Bit) : Measurable (observe s) :=
  Measurable.of_eval fun i => (measurable_pi_apply (i : Bit)).comp Plane.measurable_word

theorem measurable_rows (s t S T : Finset Bit) : Measurable (rows s t S T) :=
  ((measurable_observe s).prodMk (measurable_observe (S \ s))).prodMk
    ((measurable_observe t).prodMk (measurable_observe (T \ t)))

variable (ν : ProbabilityMeasure Config) {s t S T : Finset Bit}

theorem rows_probability (D : Finset Bit) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T)
    (x : Label.Plane.Row s t S T) (k : Pattern (D \ (S ∪ T))) :
    ν.toMeasure.real (cell (rows s t S T) x ∩ cell (observe (D \ (S ∪ T))) k) =
      Label.Plane.array (Plane.data ν) D hs ht hd x k := by
  obtain ⟨⟨x,u⟩,y,v⟩ := x
  rw [Label.Plane.array_apply, Plane.data, ProbabilityMeasure.toMeasure_map, measureReal_def,
    measureReal_def, Measure.map_apply Plane.measurable_word
      (((measurableSet_cylinder x).inter (measurableSet_cylinder u)).inter
       ((measurableSet_cylinder y).inter (measurableSet_cylinder v)) |>.inter (measurableSet_cylinder k))]
  congr 2
  ext σ
  simp only [cell, Set.mem_ofPred_eq, Set.mem_inter_iff, rows, Prod.mk.injEq,
    Set.mem_preimage, UniqueCFT.Entropy.cylinder, observe]

variable {I J K L : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Nonempty I] [Nonempty J]

theorem plane_channel (D : Finset Bit) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T)
    (hD : S ∪ T ⊆ D) (a : Pattern s × Pattern (S \ s) → I)
    (b : Pattern t × Pattern (T \ t) → J) (c : Pattern (S \ s) → K) (e : Pattern (T \ t) → L)
    (G : K × L → Matrix (I × J) (I × J) ℝ) {δ d ε : ℝ} (hd' : 0 ≤ d) (hε : 0 ≤ ε)
    (hf : let P := Label.Plane.array (Plane.data ν) D hs ht hd
          Label.leftError a P + Label.rightError b P ≤ δ)
    (hc : Label.ringError c e (fun w => ν.toMeasure.real (cell (ring (rows s t S T)) w)) ≤ d)
    (hg : let q := rows s t S T
          let z := observe (D \ (S ∪ T))
          (∑ i, ∑ j, ∫ x, |data (ring q) z ν.toMeasure (signal q a b i) (signal q a b j) x -
            G (Prod.map c e (ring q x)) i j| ∂ν.toMeasure) ≤ ε) :
    Via (I × K) (J × L) (price δ d ε) (Mutual.finiteJoint (Plane.data ν) D (hd.mono hs ht))
      (Mutual.finiteJoint (Plane.data ν) D hd) := by
  have h := channel a b (measurable_rows _ _ _ _) (measurable_observe _)
    (rows_probability ν D hs ht hd) (Label.Plane.array_total _ _ _ _ _) c e G hd' hε hf hc hg
  rw [← Label.Plane.discard_state (Plane.data ν) D hs ht hd hD]
  apply Via.pre (ofEquiv (Mutual.subsetSplit hs)) (ofEquiv (Mutual.subsetSplit ht))
  rw [← Label.Plane.state_channel]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
