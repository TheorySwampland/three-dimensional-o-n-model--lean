module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Reveal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose
import Mathlib.Tactic.FinCases

/-! At the aligned pose the swept sample is the exact physical sample.
A regular rectangular enlargement therefore transports its original spin record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Critical Filter MeasureTheory Metric Set Bornology UniqueCFT.Entropy
open Plane.Bridge (Config)
open Entry.Reveal (seen)
open NonGaussian (betaChi)
open Recovery.Cell (information information_eq)
open Recovery.Plane (Realization Transports)
open Recovery.Plane.Contact (sampledInformation planePosition collarRegion collarOuter
  collarOuter_window collarOuter_isOpen exceptional exists_rectangular_parameter)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Footprint (J)
open Recovery.Strong.Mesh (field)
open scoped Topology

def alignedPose : ℕ → Circle × ℂ := fun _ => (1,0)

theorem alignedPose_cell (i : ℕ) : (alignedPose i).2 ∈ Sweep.cell := by
  simp [alignedPose,Sweep.mem_cell]

/-- Sampling with the identity angle and zero displacement reads the exact physical positions. -/
theorem sampledInformation_aligned {t : ℕ → ℝ} {a : ℕ → Spacing}
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) {U : Set ℂ} (hU : Sweep.Window U) (i : ℕ) :
    sampledInformation (a i) U = seen ↑(sites t alignedPose U i) := by
  have hset : planePosition (a i) ⁻¹' U = (↑(sites t alignedPose U i) : Set Sweep.Site) := by
    ext x
    let N := Real.exp (t i)
    have hN : 0 < N := Real.exp_pos _
    change planePosition (a i) x ∈ U ↔ x ∈ Sweep.sites (1,0) (Sweep.magnify N U)
    rw [Sweep.mem_sites (hU.magnify hN).bounded]
    have hx : Sweep.position (1,0) x = Sweep.embed x := by simp [Sweep.position]
    have hp : planePosition (a i) x = N⁻¹ • Sweep.position (1,0) x := by
      rw [Outer.planePosition_eq,he i,hx]
    rw [hp]
    constructor
    · intro h
      refine ⟨_,h,?_⟩
      exact smul_inv_smul₀ hN.ne' _
    · rintro ⟨y,hy,hxy⟩
      change N • y = Sweep.position (1,0) x at hxy
      rw [← hxy,inv_smul_smul₀ hN.ne']
      exact hy
  change information (Plane.place '' (planePosition (a i) ⁻¹' U)) = _
  rw [information_eq,hset]
  rfl

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))

/-- A separated enlargement of the aligned patch has a strongly transported spin record. -/
theorem aligned_transport (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    {U V : Set ℂ} (hoU : IsOpen U) (hbU : IsBounded U) (hUV : Disjoint (closure U) (closure V)) :
    ∃ P X : Set ℂ, IsOpen P ∧ Sweep.Window P ∧ closure U ⊆ P ∧ IsOpen X ∧
      Sweep.Window X ∧ closure P ⊆ X ∧ Disjoint X V ∧
      ∃ J₀, Transports ρ ν.toMeasure μ π g (fun i => seen ↑(sites t alignedPose P i)) J₀ := by
  obtain ⟨d,hd,hsep⟩ := hUV.exists_cthickenings hbU.isCompact_closure isClosed_closure
  let X := thickening d (closure U)
  have hX : IsOpen X := isOpen_thickening
  have hXW : Sweep.Window X := ⟨hX.measurableSet,hbU.closure.thickening⟩
  have hXV : Disjoint X V := hsep.mono (thickening_subset_cthickening _ _)
    (subset_closure.trans (self_subset_cthickening _))
  have hEmpty : Sweep.Window (∅ : Set ℂ) := ⟨MeasurableSet.empty,isBounded_empty⟩
  obtain ⟨A,B,u,v,s,hu,hv,_,hUin,_,hUP,_,hPX,_,_,h₀,h₁,h₂,h₃,h₄,h₅⟩ :=
    exists_rectangular_parameter μ (A := U) (B := ∅) (X := X) (Y := ∅)
      ⟨hoU.measurableSet,hbU⟩ hEmpty hX isOpen_empty (self_subset_thickening hd _)
      (by simp) (by simp)
  let P := collarOuter A u s
  have hP : Sweep.Window P := collarOuter_window A u s
  have hreg (i : Fin 6) : s ∉ exceptional μ (collarRegion A B u v i) := by
    fin_cases i
    exacts [h₀,h₁,h₂,h₃,h₄,h₅]
  have htP : Transports ρ ν.toMeasure μ π g (fun i => sampledInformation (a i) P) (J μ P) :=
    Outer.buffered_transport r hν hS ha hlim hμ hu hv
      (e := fun _ => 0) (p := fun n => planePosition (a n))
      (A := fun i n => planePosition (a n) ⁻¹' collarRegion A B u v i s)
      tendsto_const_nhds (.of_forall fun n x => by simp)
      (.of_forall fun _ _ => ⟨Subset.rfl,preimage_mono subset_closure⟩) hreg
      (fun _ h => Recovery.Plane.Contact.interior r hi h)
      (Recovery.Plane.Footprint.Exterior.collar r hν hS ha hlim hμ A B hu hv) 0
  refine ⟨P,X,collarOuter_isOpen A u s,hP,hUin.trans (subset_closure.trans hUP),
    hX,hXW,hPX,hXV,J μ P,?_⟩
  have heq : (fun i => sampledInformation (a i) P) = fun i => seen ↑(sites t alignedPose P i) :=
    funext (sampledInformation_aligned he hP)
  rw [← heq]
  exact htP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
