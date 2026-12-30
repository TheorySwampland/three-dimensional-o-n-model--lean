module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Supply.Reset
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Supply.Reset

/-! Every split of a valid drawing gives regular thermal records
for both holes, their union and each of the two collars. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Set
open Equator.Loop.Time
open Lower.Frame (Halo group group_open group_subset group_union ring_union ringed)
open Arm.Product.Physical (Holes)
open Recovery.Strong.Mesh (field)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    (hi : Opening.Expands r)

include r hS hβ hi

theorem holes_physical {ι : Type} [Finite ι] {g : ι → Halo} {t₀ : ℝ} (hv : Lower.Frame.Halo.Valid g μ t₀)
    {I : Set ι} (hI : I.Nonempty) (hIc : Iᶜ.Nonempty) {X Y : Set ℂ} (hX : IsOpen X) (hY : IsOpen Y)
    (bX : Bornology.IsBounded X) (bY : Bornology.IsBounded Y)
    (hXc : closure (group (fun i => (g i).outer t₀) I) ⊆ X)
    (hYc : closure (group (fun i => (g i).outer t₀) Iᶜ) ⊆ Y) (hd : Disjoint (closure X) (closure Y)) :
    Holes ρ β μ π G a (group (fun i => (g i).hole t₀) I) (group (fun i => (g i).hole t₀) Iᶜ)
      (group (fun i => (g i).outer t₀) I \ group (fun i => (g i).hole t₀) I)
      (group (fun i => (g i).outer t₀) Iᶜ \ group (fun i => (g i).hole t₀) Iᶜ) X Y := by
  have hregular (K : Set ι) := Halo.exterior r hS hβ hi hv.smooth K
  have hring (K : Set ι) : Opening.Regular ρ β μ π G a
      (group (fun i => (g i).outer t₀) K \ group (fun i => (g i).hole t₀) K)ᶜ := by
    have hc := Halo.collar r hS hβ hi hv.smooth K K
    have hset : (closure (group (fun i => (g i).outer t₀) K \ group (fun i => (g i).hole t₀) K)ᶜ)ᶜ =
        group (fun i => (g i).outer t₀) K \ closure (group (fun i => (g i).hole t₀) K) := by
      rw [closure_compl,compl_compl,Set.sdiff_eq,interior_inter,
        (group_open (fun i => (g i).outer_open t₀) K).interior_eq,interior_compl]
      rfl
    unfold Opening.Regular
    rw [hset]
    simp only [compl_compl]
    exact hc
  have hp := ringed hv I
  have hq := ringed hv Iᶜ
  rw [compl_compl] at hq
  have hne (K : Set ι) (hK : K.Nonempty) : (group (fun i => (g i).hole t₀) K).Nonempty := by
    obtain ⟨i,hi'⟩ := hK
    exact (hv.inhabited i).mono (group_subset (h := fun i => (g i).hole t₀) hi')
  have hmeas (K : Set ι) : MeasurableSet
      (group (fun i => (g i).outer t₀) K \ group (fun i => (g i).hole t₀) K) :=
    (group_open (fun i => (g i).outer_open t₀) K).measurableSet.diff
      (group_open (fun i => (g i).hole_open t₀) K).measurableSet
  refine ⟨hp,hq,hne I hI,hne Iᶜ hIc,hmeas I,hmeas Iᶜ,hregular I,hregular Iᶜ,?_,hring I,hring Iᶜ,
    hX,hY,bX,bY,?_,?_,hd⟩
  · have hu : group (fun i => (g i).hole t₀) I ∪ group (fun i => (g i).hole t₀) Iᶜ = Lower.Frame.Halo.holes g univ t₀ := by
      rw [group_union]
      simp [Lower.Frame.Halo.holes]
    rw [hu]
    exact hregular univ
  · rwa [ring_union hv I]
  · rwa [ring_union hv Iᶜ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame
end
