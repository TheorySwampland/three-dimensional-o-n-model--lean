module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Transport

/-! The exact lattice records of a collection of holes and collars
converge to their magnetic footprints at simultaneous regular widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame.Halo

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Set
open Equator.Loop.Time.Lower.Frame (Mask Halo)
open Equator.Loop.Time.Lower.Frame.Halo (Smooth window window_open window_mono window_le record
  holes covers margin)
open Planar.Recovery.Plane.Contact (sampledInformation)
open Planar.Recovery.Plane.Footprint (J)
open Recovery.Strong.Mesh (field)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open Equator.Contact.Outer.Multiply (sampledInformation_mono)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    {ι : Type*} [Finite ι]
    (r : Surface.Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    (hi : Opening.Expands r) {g : ι → Halo} {t : ℝ} (h : Smooth g μ t)

include r hS hβ hi h

theorem transports (m : Mask ι) {D : Set ℂ}
    (hlo : window g m t ⊆ D) (hhi : D ⊆ Equator.Loop.Time.Lower.Frame.Halo.record g m t) :
    Opening.Transports ρ β μ π G (fun n => sampledInformation (a n) D)
      (J μ (window g m t)) := by
  refine Opening.transport r hS hβ
    (fun _ => Recovery.Cell.information_le _) (h m) (fun s _ => window_open g m s) ?_ ?_
  · intro s hs c δ hδ hc x hx hb
    obtain ⟨f,hf,hlim⟩ := Opening.interior r hi (window_open g m s)
      c δ hδ hc x hx hb
    refine ⟨f,fun n => lpMeas_mono ρ (MeasurableSpace.comap_mono ?_) (hf n),hlim⟩
    exact sampledInformation_mono (a n) ((window_mono g m hs.le).trans hlo)
  intro s hs
  obtain ⟨ε,hε,hsub⟩ := margin g hs
  exact Opening.Exterior.limit r hS hβ
    (Opening.plane r hS hβ (Guard.corner Current.bounded_twist))
    (Guard.corner Current.bounded_twist) (Guard.slit_of_twist Current.bounded_twist) hε (window_open g m s)
    ((Metric.thickening_subset_of_subset ε hhi).trans (hsub m))

theorem exterior (I : Set ι) :
    Opening.Transports ρ β μ π G (fun n => sampledInformation (a n) (holes g I t)ᶜ)
      (J μ (closure (holes g I t))ᶜ) := by
  have huv (U : Set ℂ) : univ \ U = Uᶜ := by ext; simp
  simpa only [Equator.Loop.Time.Lower.Frame.Halo.record,window,covers,huv] using
    transports r hS hβ hi h (none,I) (window_le _ _ _) Subset.rfl

theorem collar (I K : Set ι) :
    Opening.Transports ρ β μ π G
      (fun n => sampledInformation (a n) (covers g (some K) t \ holes g I t))
      (J μ (covers g (some K) t \ closure (holes g I t))) :=
  transports r hS hβ hi h (some K,I) (window_le _ _ _) Subset.rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame.Halo
end
