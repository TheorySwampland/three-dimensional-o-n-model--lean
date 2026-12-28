module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Group

/-! Two panels on one fixed cell partition. Disjointness gives
a pointwise formula for the weights on each cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open Letter.Window (Near)
open scoped ENNReal

open Mesh.Height.Minimum (cube mem_cube measurable_cube volume_cube)
open Block.Band (main mid unit start stop margin)
open Block (center width)
open Classical

variable {I : Type} [Fintype I]
    {n L : ℕ} {c v : Site} {C : Near × I → Finset Site} {tag : Near × I → Bool}
    {m δ : ℝ}

theorem mem_targets {b : Bool} {x : Site} :
    x ∈ targets C tag b ↔ ∃ i, tag i = b ∧ x ∈ C i := by simp [targets]

theorem Test.subset (h : Test n c L v C tag) (b : Bool) :
    targets C tag b ⊆ Block.Band.domain c L v := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_targets.mp hx
  apply Block.Band.ball_subset_domain (m := 3) (by decide)
  rw [← h.cover]
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩

def table (C : Near × I → Finset Site) (tag : Near × I → Bool)
    (m : ℝ) (a : Near × I → ℝ) (b : Bool) : Ramp.Panel where
  support := targets C tag b
  weight x := ∑ i, if x ∈ C i then m * (1+a i) else 0

theorem Test.weight (h : Test n c L v C tag) {i : Near × I} {x : Site} (hx : x ∈ C i)
    (m : ℝ) (a : Near × I → ℝ) (b : Bool) :
    (table C tag m a b).weight x = m * (1+a i) := by
  change (∑ j, if x ∈ C j then m * (1+a j) else 0) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),ite_eq_left hx]
  exact fun j _ hji => ite_eq_right (Finset.disjoint_right.mp (h.cells hji) hx)

def speed (c : Site) (L : ℕ) (v : Site) (C : Near × I → Finset Site)
    (tag : Near × I → Bool) (m δ : ℝ) (x : Site) (k : Fin n) : ℝ :=
  if ∃ i, x ∈ C i ∧ hit n c L v C tag i k then m * δ else 0

def family (c : Site) (L : ℕ) (v : Site) (C : Near × I → Finset Site)
    (tag : Near × I → Bool) (m δ : ℝ) (a : Near × I → ℝ) (b : Bool)
    (u : Fin n → ℝ) : Ramp.Panel :=
  table C tag m (fun i => a i + δ * amount c L v C tag i u) b

theorem Test.speed_eq (h : Test n c L v C tag) {i : Near × I} {x : Site}
    (hx : x ∈ C i) (m δ : ℝ) (k : Fin n) :
    speed c L v C tag m δ x k = if hit n c L v C tag i k then m * δ else 0 := by
  have hu : (∃ j, x ∈ C j ∧ hit n c L v C tag j k) ↔ hit n c L v C tag i k := by
    refine ⟨?_,fun hh => ⟨i,hx,hh⟩⟩
    rintro ⟨j,hj,hh⟩
    have he : j = i := Classical.byContradiction fun hn => Finset.disjoint_left.mp (h.cells hn) hj hx
    exact he ▸ hh
  simp only [speed,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height
end
