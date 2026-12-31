module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Scalar.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Signal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Project

/-! The coefficients of the actual exterior forecast are complex magnetic scalars. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Coefficient

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Contact.Outer.Multiply.Clamp Equator.Contact.Outer.Multiply.Clamp.Inner
open Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open Equator.Plane (block)
open Equator.Plane.Bridge.Bits (table)
open Entry (Rim rim)
open Recovery.Plane.Contact (sampledInformation)
open Recovery.Plane.Footprint (J)
open Recovery.Strong.Mesh (field)
open scoped Topology MeasureTheory Matrix.Norms.L2Operator

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {β : ℕ → Band}
    {S : LatticeFamily} {z : ℕ → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {t : ℕ → ℝ} {V : Ultrafilter Index} {A C B D : Set ℂ}

local notation "Aₛ" => sites t alignedPose A
local notation "Cₛ" => sites t alignedPose C
local notation "Bₛ" => sites t alignedPose B
local notation "Dₛ" => sites t alignedPose D

set_option maxHeartbeats 1000000 in
theorem project
    (r : Realization ρ β μ π g (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ) (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    (hj : Tendsto (Prod.fst : Index → ℕ) V atTop)
    (hA : Sweep.Window A) (hC : Sweep.Window C) (hB : Sweep.Window B) (hD : Sweep.Window D)
    (hAC : A ⊆ C) (hCB : C ⊆ B) (hBD : B ⊆ D)
    (hsep : Disjoint (closure C) (closure (D \ B))) (k : ℕ → ℕ)
    (htZ : Product.Rows.Digits ρ β μ π g (fun n => Dₛ n \ Bₛ n) k)
    {d : ∀ p : Index, Rim (Aₛ p.1) (Cₛ p.1) (k p.1) → ℂ}
    {W : ∀ p : Index, Rim (Aₛ p.1) (Cₛ p.1) (k p.1) →
      Rim (Cₛ p.1) (Bₛ p.1) (k p.1) → Rim (Bₛ p.1) (Dₛ p.1) (k p.1) → ℝ}
    (hd : ∀ p u, ‖d p u‖ ≤ 1)
    (hW : Multiply.Signal ρ μ π g Prod.fst V (fun p σ =>
      W p (rim (Aₛ p.1) (Cₛ p.1) (k p.1) σ) (rim (Cₛ p.1) (Bₛ p.1) (k p.1) σ)
        (rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ))) :
    Multiply.Magnetic.ComplexScalar ρ μ π g V (fun p σ =>
      let z₀ := rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ
      let T := Sites.table (XY.freeState (β p.1)) (Aₛ p.1) (Cₛ p.1) (Bₛ p.1) (Dₛ p.1) (k p.1)
      ∑ u, ∑ y, ((ringColumn T u (y,z₀) / massZ T z₀ : ℝ) : ℂ) *
        (d p u * (W p u y z₀ : ℂ))) := by
  let w (p : Index) (σ : Config) :=
    W p (rim (Aₛ p.1) (Cₛ p.1) (k p.1) σ) (rim (Cₛ p.1) (Bₛ p.1) (k p.1) σ)
      (rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ)
  let digit (n : ℕ) := table (block (k n) (Dₛ n \ Bₛ n))
  have hdigit (n : ℕ) : digit n ≤ sampledInformation (a n) (closure (D \ B)) := by
    refine le_trans ?_ (sampledInformation_mono _ subset_closure)
    rw [sampledInformation_aligned he (hD.sdiff hB) n,aligned_diff hD hB t]
    exact Entry.table_le_seen _ _
  have hw (p : Index) : Measurable[sampledInformation (a p.1) D] (w p) := by
    rw [sampledInformation_aligned he hD p.1]
    have hrec := comap_measurable (m := inferInstance) (Sites.fullRecord (Aₛ p.1) (Cₛ p.1)
      (Bₛ p.1) (Dₛ p.1) (k p.1))
    rw [Sites.fullRecord_comap (k p.1) (sites_mono hC hAC t alignedPose p.1)
      (sites_mono hB hCB t alignedPose p.1) (sites_mono hD hBD t alignedPose p.1)] at hrec
    exact ((measurable_of_countable fun v => W p v.1 v.2.1 v.2.2).comp hrec).mono
      ((Entry.table_le_seen _ _).trans (Entry.Reveal.seen_mono
        (Finset.coe_subset.mpr Finset.sdiff_subset))) le_rfl
  obtain ⟨M,hM,hwbound⟩ := hW.bounded
  obtain ⟨J,hJ⟩ := htZ
  have hreal (d₀ : ∀ p : Index, Rim (Aₛ p.1) (Cₛ p.1) (k p.1) → ℝ)
      (hd₀ : ∀ p u, |d₀ p u| ≤ 1) :
      Scalar ρ μ π g Prod.fst V (fun p σ =>
        let z₀ := rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ
        let T := Sites.table (XY.freeState (β p.1)) (Aₛ p.1) (Cₛ p.1) (Bₛ p.1) (Dₛ p.1) (k p.1)
        ∑ u, ∑ y, (ringColumn T u (y,z₀) / massZ T z₀) * (d₀ p u * W p u y z₀)) := by
    let f (p : Index) (σ : Config) := d₀ p (rim (Aₛ p.1) (Cₛ p.1) (k p.1) σ)
    have hf (p : Index) : Measurable[sampledInformation (a p.1) (closure C)] (f p) := by
      refine Measurable.mono ?_ (sampledInformation_mono _
        (sdiff_subset.trans subset_closure : C \ A ⊆ closure C)) le_rfl
      rw [sampledInformation_aligned he (hC.sdiff hA) p.1,aligned_diff hC hA t]
      exact (measurable_of_countable (d₀ p)).comp (Entry.measurable_rim_seen _ _ _)
    have hproj := Product.aligned_project_scalar r hS hβ ht he hi
      hC.bounded.isCompact_closure ((hD.sdiff hB).bounded.isCompact_closure) hsep hD.bounded
      hf hw (hM.trans (le_max_right 1 M))
      (fun p σ => (hd₀ p _).trans (le_max_left 1 M))
      (fun p σ => (hwbound p σ).trans (le_max_right 1 M)) hW.scalar hdigit hJ hj
    exact Product.Scalar.congr hproj r.mesh (.of_forall fun p =>
      Sites.record_forecast (XY.freeState (β p.1)) (k p.1) (fun u y z₀ => d₀ p u * W p u y z₀))
  constructor
  · simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_mul,sub_zero] using
      hreal (fun p u => (d p u).re) (fun p u => (Complex.abs_re_le_norm _).trans (hd p u))
  · simpa only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_mul,zero_add,add_zero] using
      hreal (fun p u => (d p u).im) (fun p u => (Complex.abs_im_le_norm _).trans (hd p u))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Coefficient
end
