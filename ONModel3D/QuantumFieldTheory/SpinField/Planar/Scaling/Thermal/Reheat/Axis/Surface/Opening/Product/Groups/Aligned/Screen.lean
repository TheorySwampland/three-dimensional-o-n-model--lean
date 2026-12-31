module

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Slit.Twist
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Regression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Represented
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Window

/-! A strongly convergent label from a separated enlargement gives a bounded predictor
for every test on the original inner sample, uniformly over the exterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram Set Bornology UniqueCFT.Entropy
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Contact.Outer.Entry.Reveal (seen seen_le seen_mono)
open Recovery.Plane.Contact (sampledInformation)
open Recovery.Strong.Mesh (field)
open Recovery.Separation.Transfer (Square)
open Equator.Contact.Outer.Redraw (flag)
open scoped Topology

/-- The finite predictor is chosen for the inner test before the exterior test is supplied.
Its underlying label keeps the same alphabet on every lattice and at the magnetic limit. -/
theorem aligned_decorrelation {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ β μ π g (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ) (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    {U V : Set ℂ} (hoU : IsOpen U) (hbU : IsBounded U) (hoV : IsOpen V) (hbV : IsBounded V)
    (hUV : Disjoint (closure U) (closure V)) {η : ℝ} (hη : 0 < η) :
    ∃ P : Set ℂ, IsOpen P ∧ Sweep.Window P ∧ closure U ⊆ P ∧ Disjoint (closure P) V ∧
      ∃ (k : ℕ) (L : Field 2 → Fin k) (f : ℕ → Config → Fin k),
        Measurable L ∧ (∀ n, Measurable[sampledInformation (a n) P] (f n)) ∧
        (∀ i, Square ρ (fun n x => flag i (f n (π n x))) (fun x => flag i (L (g x)))) ∧
        ∀ᶠ n in atTop, ∀ d : Config → ℝ, Measurable[sampledInformation (a n) U] d →
          (∀ x, 0 ≤ d x ∧ d x ≤ 1) →
          ∃ c : Fin k → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧
            ∀ w : Config → ℝ, Measurable[sampledInformation (a n) V] w →
              (∀ᵐ x ∂(XY.freeState (β n)).toMeasure, |w x| ≤ 1) →
              |∫ x, (d x - c (f n x)) * w x ∂(XY.freeState (β n)).toMeasure| ≤ 10*η := by
  classical
  let δ : ℝ := min η 1
  have hδ : 0 < δ := lt_min hη zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδη : δ ≤ η := min_le_left _ _
  have hU : Sweep.Window U := ⟨hoU.measurableSet,hbU⟩
  have hV : Sweep.Window V := ⟨hoV.measurableSet,hbV⟩
  have hEmpty : Sweep.Window (∅ : Set ℂ) := ⟨MeasurableSet.empty,isBounded_empty⟩
  obtain ⟨P,X,hoP,hP,hUP,hoX,hX,hPX,hXV,J,hTrans⟩ :=
    Surface.Plane.Arm.Collar.Entry.aligned_transport r hS hR he hi (Guard.corner Current.bounded_twist) hoU hbU hUV
  let _ : MeasurableSpace (Field 2) := instMeasurableSpaceField 2
  have hsite (n : ℕ) : Disjoint (sites t alignedPose P n) (sites t alignedPose V n) :=
    sites_disjoint hP hV (hXV.mono_left (subset_closure.trans hPX)) t alignedPose n
  obtain ⟨D,E,b,c,j,k,hb,hc,hest⟩ := Surface.Plane.Arm.Collar.Entry.ring_estimate hS hR hδ hδ₁ ht he
    alignedPose alignedPose_cell hP hV hEmpty hEmpty hX hoX hPX hXV hsite
  have hempty (n : ℕ) : sites t alignedPose (∅ : Set ℂ) n = ∅ := by
    change Sweep.sites (alignedPose n) (Sweep.magnify (Real.exp (t n)) ∅) = ∅
    rw [Sweep.magnify,Set.image_empty]
    ext x
    rw [Sweep.mem_sites isBounded_empty]
    simp
  simp only [hempty,Finset.sdiff_empty] at hest
  let B := Recovery.Cell.Row j × Recovery.Cell.Row k
  let u (φ : Field 2) : B := (Recovery.Cell.read b j φ,Recovery.Cell.read c k φ)
  let v (n : ℕ) (σ : Config) : B := (Opening.Block.Distance.sample S z a b j n σ,Opening.Block.Distance.sample S z a c k n σ)
  have hu : Measurable u :=
    (Recovery.Cell.measurable_read b j).prodMk (Recovery.Cell.measurable_read c k)
  have hv (n : ℕ) : Measurable (v n) :=
    (Opening.Block.Distance.measurable hS z a b j n).prodMk
      (Opening.Block.Distance.measurable hS z a c k n)
  obtain ⟨N,L,f,hL,hf,hSq,hscore⟩ :=
    Surface.Plane.Arm.Collar.Entry.score r.mesh r.field hTrans (Surface.Plane.Arm.Collar.Entry.represented_of_realization r hS hR J)
      hu hv (Surface.Plane.Arm.Collar.Entry.mark_sample r hb hc j k) (add_pos hδ hδ)
  let e := Fintype.equivFin (B → Fin (N+1))
  let L' := e ∘ L
  let f' n := e ∘ f n
  have hLm : Measurable L := measurable_to_countable' hL
  have hfm (n : ℕ) : Measurable[seen ↑(sites t alignedPose P n)] (f n) := by
    let _ : MeasurableSpace Config := seen ↑(sites t alignedPose P n)
    exact measurable_to_countable' (hf n)
  have hf' (n : ℕ) : Measurable[sampledInformation (a n) P] (f' n) := by
    rw [sampledInformation_aligned he hP n]
    exact (measurable_of_countable e).comp (hfm n)
  have hflag (i : Fin _) (x : B → Fin (N+1)) : flag i (e x) = flag (e.symm i) x := by
    simp only [flag,← e.eq_symm_apply]
  refine ⟨P,hoP,hP,hUP,hXV.mono_left hPX,_,L',f',
    (measurable_of_countable e).comp hLm,hf',fun i => ?_,?_⟩
  · simpa only [L',f',Function.comp_apply,hflag] using hSq (e.symm i)
  filter_upwards [hest,hscore] with n hn hs
  intro d hdm hdb
  rw [sampledInformation_aligned he hU n] at hdm
  have hdP : Measurable[seen ↑(sites t alignedPose P n)] d :=
    hdm.mono (seen_mono (Finset.coe_subset.mpr
      (sites_mono hP (subset_closure.trans hUP) t alignedPose n))) le_rfl
  obtain ⟨C,hC,hcoef⟩ := estimate_predictor hn (seen_le _) (seen_le _) (hfm n) hs hdP hdb
  refine ⟨C ∘ e.symm,fun i => hC (e.symm i),?_⟩
  intro w hwm hwb
  rw [sampledInformation_aligned he hV n] at hwm
  have h := (hcoef w hwm hwb).trans (mul_le_mul_of_nonneg_left hδη (by norm_num))
  simpa only [f',Function.comp_apply,Equiv.symm_apply_apply] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product
end
