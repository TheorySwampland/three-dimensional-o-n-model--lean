module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Disjoint

/-! Each summand of the matching expansion is a product of kernels
on disjoint coordinate pairs and is therefore square integrable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate


open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open NonGaussian.Bridge.Arm
open Thermal.Infrared.Replica.Matching (charge)
open Angular.Lattice (gap gap_one)
namespace Response

variable {I : Type} {α C : ℝ}

section Pairing

variable [DecidableEq I]

variable [Fintype I]

theorem edges_mem {D : Set (Point 2)} (hD : IsCompact D) (hl : 0 < α)
    (hu : α < 3/2) (C : ℝ) (P N : List I) (hp : P.Nodup) (hn : N.Nodup)
    (hd : ∀ i ∈ P, ∀ j ∈ N, i ≠ j) :
    MemLp (edges α C P N) 2 (Measure.pi (fun _ : I => volume.restrict D)) := by
  let _ : IsFiniteMeasure (volume.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top⟩
  induction P generalizing N with
  | nil => exact memLp_const 1
  | cons i P ih =>
    rw [show edges α C (i::P) N = (fun z => legSum N
      (fun j => C * gap α (z i) (z j) * edges α C P (N.erase j) z)) by rfl]
    refine sum_mem N (fun j z => C * gap α (z i) (z j) * edges α C P (N.erase j) z) ?_
    intro j hj
    have ht := ih (N.erase j) (List.nodup_cons.mp hp).2 (hn.erase j)
      (fun k hk l hm => hd _ (List.mem_cons_of_mem _ hk) _ (List.erase_subset hm))
    refine disjoint (volume.restrict D) (hd i List.mem_cons_self j hj)
      ((gap_mem hD hl hu).const_mul C) ht ?_
    intro z w hh
    refine edges_eq α C P (N.erase j) fun k hk => hh k ?_ ?_
    · rintro rfl
      exact hk.elim (List.nodup_cons.mp hp).1
        (fun hi => hd _ List.mem_cons_self _ (List.erase_subset hi) rfl)
    rintro rfl
    exact hk.elim (fun he => hd _ (List.mem_cons_of_mem _ he) _ hj rfl)
      (hn.not_mem_erase)

end Pairing

variable [Fintype I]

theorem major_mem {D : Set (Point 2)} (hD : IsCompact D) (hl : 0 < α)
    (hu : α < 3/2) (C : ℝ) (q : I → Bool) :
    MemLp (major α C q) 2 (Measure.pi (fun _ : I => volume.restrict D)) := by
  classical
  unfold major
  apply edges_mem hD hl hu _ _ _ (Finset.nodup_toList _) (Finset.nodup_toList _)
  intro i hi j hj he
  subst j
  exact (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
    (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
