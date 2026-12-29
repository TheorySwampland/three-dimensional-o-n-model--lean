module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Limits

/-! Transport for all partially exposed lattice records, including hole boundaries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Filter MeasureTheory Set Critical StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Plane (Realization Transports)
open Recovery.Plane.Contact (sampledInformation)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Footprint (J)
open Recovery.Strong.Mesh (field)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open Equator.Contact.Outer.Multiply (sampledInformation_mono)
open scoped Topology

namespace Halo

variable {ι Ξ : Type*} [Finite ι] [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hi : Expands r) {g : ι → Halo} {t : ℝ} (h : Smooth g μ t)

include r hν hS ha hl hn hi h

/-- The lattice record may include every boundary spin of every omitted hole.
Its magnetic footprint is taken on the corresponding open exterior. -/
theorem transports (m : Mask ι) {D : Set ℂ}
    (hlo : window g m t ⊆ D) (hhi : D ⊆ record g m t) :
    Transports ρ ν.toMeasure μ π G (fun n => sampledInformation (a n) D)
      (J μ (window g m t)) := by
  refine Recovery.Plane.Contact.transport r hν hS ha hl hn
    (fun _ => Recovery.Cell.information_le _) (h m) (fun s _ => window_open g m s) ?_ ?_
  · intro s hs c δ hδ hc x hx hb
    obtain ⟨f,hf,hlim⟩ := Recovery.Plane.Contact.interior r hi (window_open g m s)
      c δ hδ hc x hx hb
    refine ⟨f,fun n => lpMeas_mono ρ (MeasurableSpace.comap_mono ?_) (hf n),hlim⟩
    exact sampledInformation_mono (a n) ((window_mono g m hs.le).trans hlo)
  intro s hs
  obtain ⟨ε,hε,hsub⟩ := margin g hs
  exact Recovery.Plane.Footprint.Exterior.limit r hν hS ha hl hn hε (window_open g m s)
    ((Metric.thickening_subset_of_subset ε hhi).trans (hsub m))

theorem exterior (I : Set ι) :
    Transports ρ ν.toMeasure μ π G (fun n => sampledInformation (a n) (holes g I t)ᶜ)
      (J μ (closure (holes g I t))ᶜ) := by
  have huv (U : Set ℂ) : univ \ U = Uᶜ := by ext; simp
  simpa only [record,window,covers,huv] using
    transports r hν hS ha hl hn hi h (none,I) (window_le _ _ _) Subset.rfl

theorem collar (I K : Set ι) :
    Transports ρ ν.toMeasure μ π G
      (fun n => sampledInformation (a n) (covers g (some K) t \ holes g I t))
      (J μ (covers g (some K) t \ closure (holes g I t))) :=
  transports r hν hS ha hl hn hi h (some K,I) (window_le _ _ _) Subset.rfl

end Halo

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
