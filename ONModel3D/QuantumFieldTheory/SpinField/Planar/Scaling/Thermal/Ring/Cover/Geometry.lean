module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Reweight.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! The two deletion surfaces of the critical crossing experiment.
The interior surface may touch the first observation layer when the
small radius rounds to one. Both its endpoints remain inside the
closed neighborhood of the near source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Critical.Cut
open Stress.Fixed.Construction.WallGate
open Thermal.Ring (inner radius)

variable {B K n : ℕ} {p : Wall.Pair}

/-- The exact integer hole in the two-cut volume. -/
def hole (B K n : ℕ) := box ⌊inner B K / (8 * B : ℝ) * n⌋₊

def first (B K n : ℕ) := crossing (hole B K n)
def second (B n : ℕ) := Door.cuts (4*B*n)

theorem hole_subset (hg : Wall.Geometry p B K n) : hole B K n ⊆ p.A := by
  rw [hg.near,hole,Wall.small]
  let r : ℝ := inner B K / (4*B:ℝ) * n
  have hp : 1 ≤ ⌊r⌋₊ := hg.steps
  have ht : (1:ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast hp
  have hr : inner B K / (8 * B : ℝ) * n = r / 2 := by unfold r; ring
  have hl : ⌊r/2⌋₊ < ⌊r⌋₊ := (Nat.floor_lt' (by omega)).mpr (by
    linarith only [ht,Nat.lt_floor_add_one r])
  rw [hr]
  exact box_subset (show ⌊r/2⌋₊ ≤ ⌊r⌋₊-1 by omega)

theorem first_ends (hg : Wall.Geometry p B K n) (e : LatticeBond) (he : e ∈ first B K n) :
    e.1 ∈ neighborhood p.A ∧ target e ∈ neighborhood p.A :=
  endpoints_mem (incident_mono (hole_subset hg) (Finset.mem_filter.mp he).1)

theorem size (hg : Wall.Geometry p B K n) : 10 ≤ 4*B*n := by
  have hB := hg.collar
  have hn := hg.fits.outer_steps
  have h := Nat.mul_le_mul (show 3 ≤ B by omega) hn
  rw [Nat.mul_assoc]
  omega

theorem second_ends (hg : Wall.Geometry p B K n) (e : LatticeBond) (he : e ∈ second B n) :
    e.1 ∈ Door.rim (4*B*n) ∧ target e ∈ Door.rim (4*B*n) :=
  Door.cuts_rim ((show 1 ≤ 10 by decide).trans (size hg)) e he

theorem outside (hg : Wall.Geometry p B K n) : Disjoint p.D (Door.rim (4*B*n)) := by
  rw [hg.far,Wall.large]
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have ht : (0:ℝ) < (↑(4*B*n : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := size hg; omega)
  have hu := (Critical.mem_box_norm.mp hx).trans (Nat.cast_le.mpr (Nat.sub_le _ 1))
  linarith only [hu,ht,(Door.mem_rim.mp hy).1]

theorem disjoint_ends (hg : Wall.Geometry p B K n) :
    Disjoint (neighborhood p.A) (Door.rim (4*B*n)) :=
  Disjoint.mono_left p.nested (outside hg)

theorem disjoint (hg : Wall.Geometry p B K n) : Disjoint (first B K n) (second B n) :=
  Finset.disjoint_left.mpr fun e hi ho => Finset.disjoint_left.mp
    (disjoint_ends hg) (first_ends hg e hi).1 (second_ends hg e ho).1

theorem crossing_eq (hg : Wall.Geometry p B K n) :
    crossing (cutBox B K n) = first B K n ∪ second B n := by
  let Z := box (16*B*n)
  have hD : p.D ⊆ Z := by
    rw [hg.far,Wall.large]
    exact box_subset ((Nat.sub_le _ _).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
  have ho : second B n = crossing Z := by
    rw [second,Door.cuts,show 4*(4*B*n) = 16*B*n by ring]
  ext e
  have hi : e.1 ∈ hole B K n ∨ target e ∈ hole B K n → e.1 ∈ Z ∧ target e ∈ Z := by
    intro h
    have he := endpoints_mem (incident_mono (hole_subset hg) (mem_incident.mpr h))
    exact ⟨hD (p.nested he.1), hD (p.nested he.2)⟩
  change e ∈ crossing (Z \ hole B K n) ↔ e ∈ first B K n ∪ second B n
  rw [ho,first]
  by_cases h : e.1 ∈ hole B K n ∨ target e ∈ hole B K n
  · simp [mem_crossing,(hi h).1,(hi h).2,or_comm]
  · simp [mem_crossing,(not_or.mp h).1,(not_or.mp h).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover
