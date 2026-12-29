module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Factor.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Localize
import Mathlib.Analysis.Normed.Module.Basic

/-! The exterior truncation preserves a fixed compact interior hole.
Each retained weak vector is readable in the rectangle record of an
open bounded enlargement of the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust

open Critical Filter MeasureTheory Metric Set StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane (Realization)
open Equator.Contact.Outer.Multiply (rectangleRecord footprint_le_rectangle_join)
open Recovery.Plane.Contact (inside_le)
open Recovery.Plane.Footprint (exists_open_inside)
open Recovery.Plane.Footprint.Exterior (observations truncate localize)
open Recovery.Plane.Footprint.Exterior.Grid (sites)
open Recovery.Plane.Footprint.Exterior.Remote (cut cut_bounded)
open Recovery.Strong.Mesh (field)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

include hν hS ha hl hn hu in
private theorem window_of_cut {Y K : Set ℂ} (hY : IsOpen Y) (hK : IsCompact K) (hKY : K ⊆ Y)
    (m : ℕ) {y : Lp ℝ 2 μ.toMeasure}
    (hy : y ∈ observations r U (fun i => sites (a i) (cut Yᶜ m))) :
    ∃ D : Set ℂ, Sweep.Window D ∧ IsOpen D ∧ closure D ⊆ Kᶜ ∧
      y ∈ lpMeas ℝ ℝ (rectangleRecord μ D) 2 μ.toMeasure := by
  let A := cut Yᶜ m
  have hA : IsClosed A := hY.isClosed_compl.inter isClosed_closedBall
  have hAc : IsCompact A := isCompact_iff_isClosed_bounded.mpr ⟨hA,cut_bounded _ _⟩
  have hAK : A ⊆ Kᶜ := fun _ hx hk => hx.1 (hKY hk)
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  obtain ⟨p,hp⟩ := NormedSpace.exists_lt_norm ℝ ℂ R
  have hpK : p ∈ Kᶜ := fun h => (hp.not_ge (hR p h))
  have hsub : insert p A ⊆ Kᶜ := insert_subset hpK hAK
  obtain ⟨D,ho,hc,hAD,hDK⟩ :=
    exists_open_inside (hAc.insert p) hK.isClosed.isOpen_compl hsub
  have hD : Sweep.Window D := ⟨ho.measurableSet,hc.isBounded.subset subset_closure⟩
  have hne : (D ∪ D).Nonempty := ⟨p,Or.inl (hAD (mem_insert _ _))⟩
  have hfoot :=
    inside_le r hν hS ha hl hn D (subset_closure
      (localize r hν hS ha hl hn hu (cut_bounded Yᶜ m) ho
        (show closure A ⊆ D by rw [hA.closure_eq]; exact (subset_insert _ _).trans hAD) hy))
  have hr := footprint_le_rectangle_join μ ho ho (show D ⊆ D ∪ D from subset_union_left) hne
  rw [sup_idem] at hr
  exact ⟨D,hD,ho,hDK,lpMeas_mono _ hr hfoot⟩

include hν hS ha hl hn hu in
/-- Weak observations of the full exterior can be approximated by a
bounded exterior rectangle record while keeping a fixed compact hole. -/
theorem exterior_window {Y K : Set ℂ} (hY : IsOpen Y) (hK : IsCompact K) (hKY : K ⊆ Y)
    {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ observations r U (fun i => sites (a i) Yᶜ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : Set ℂ) (y : Lp ℝ 2 μ.toMeasure), Sweep.Window D ∧ IsOpen D ∧ closure D ⊆ Kᶜ ∧
      y ∈ lpMeas ℝ ℝ (rectangleRecord μ D) 2 μ.toMeasure ∧ dist x y < ε := by
  let T := {y : Lp ℝ 2 μ.toMeasure | ∃ D : Set ℂ, Sweep.Window D ∧ IsOpen D ∧ closure D ⊆ Kᶜ ∧
    y ∈ lpMeas ℝ ℝ (rectangleRecord μ D) 2 μ.toMeasure}
  have ht : x ∈ closure T := truncate r hν hS ha hl hn hu Yᶜ
    (fun m _ hy => window_of_cut r hν hS ha hl hn hu hY hK hKY m hy) hx
  obtain ⟨y,⟨D,hD,ho,hDK,hy⟩,hd⟩ := Metric.mem_closure_iff.mp ht ε hε
  exact ⟨D,y,hD,ho,hDK,hy,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust
end
