module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Vacuum.Label

/-! A partition on every sufficiently deep layer already partitions
all infinite digit words on the original lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum

open Filter
open Equator.Loop.Time.Light
open Equator.Plane (Bit)
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Hole (Reading)
open UniqueCFT.Entropy (readPattern)

variable {I K : Type} [DecidableEq I] [DecidableEq K]

def Partition (u : I → Reading) : Prop :=
  ∀ z : Bit → Bool, ∃ k : I, ∀ j : I, (u j).f (readPattern (u j).s z) =
    if k = j then 1 else 0

theorem Partition.relabel {u : I → Reading} (hu : Partition u) (e : K ≃ I) :
    Partition (fun j => u (e j)) := by
  intro z
  obtain ⟨k,hk⟩ := hu z
  refine ⟨e.symm k,fun j => (hk (e j)).trans (if_congr ?_ rfl rfl)⟩
  exact e.symm_apply_eq.symm

theorem from_waves [Fintype I] {U : Ultrafilter ℕ} (u : I → ℕ → Reading)
    (h : ∀ᶠ p in mesh (U : Filter ℕ), ∃ g : Law.Words p → I, ∀ j w,
      (u j p.1).wave p w = if g w = j then 1 else 0) :
    ∀ᶠ i in U, Partition (fun j => u j i) := by
  have hs : ∀ᶠ p in mesh (U : Filter ℕ), ∀ j, (u j p.1).s ⊆ Patch.total p :=
    eventually_all.mpr fun j => Collar.eventually_fit U (u j)
  filter_upwards [eventually_mesh.mp (h.and hs)] with i hi z
  obtain ⟨n,hn⟩ := hi.exists
  obtain ⟨m,⟨g,hg⟩,hm⟩ := hn.exists
  let w : Law.Words (i,n,m) := readPattern _ z
  refine ⟨g w,fun j => ?_⟩
  have hw := hg j w
  rw [Reading.wave,dite_eq_left (hm j)] at hw
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum
end
