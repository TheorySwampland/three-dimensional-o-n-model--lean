module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Slit.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! On thermal realizations the plane transport and the uniform
screen estimates yield truncation and localization for every free
ultrafilter on the row index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Planar.Recovery Planar.Recovery.Plane
open Planar.Recovery.Plane.Transport
open Planar.Recovery.Plane.Hole.Reduce (view radius)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open scoped RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ b μ π G (fun i => Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hQ : Reheat.Realization S b a z μ)
    (hface : Opening.Transports ρ b μ π G (fun _ => face) zeroRecord)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

open Planar.Recovery.Plane.Footprint.Exterior.Grid (sites)
open Planar.Recovery.Plane.Footprint.Exterior.Remote (cut)

variable {D E : Set ℂ} (hc : Guard.Corner) (hsl : Guard.Slit)

include hS hQ hface hu hc hsl in
theorem weak_mem {e : ℝ} (he : 0 < e) (hE : IsOpen E) (h : Metric.thickening e D ⊆ E) :
    observations r U (fun i => sites (a i) D) ≤ lpMeas ℝ ℝ (Footprint.J μ E) 2 μ.toMeasure :=
  fun _ hy => Opening.inside_le r hS hQ E (buffered r hS hQ hface hu hc hsl he hE h hy)

include hS hQ hu

theorem truncate_rows (D : Set ℂ) {T : Set (Lp ℝ 2 μ.toMeasure)}
    (hT : ∀ m, (observations r U (fun i => sites (a i) (cut D m)) : Set _) ⊆ T) :
    (observations r U (fun i => sites (a i) D) : Set _) ⊆ closure T :=
  truncate r hS hQ (Opening.plane r hS hQ (Guard.corner Current.bounded_twist)) hu
    (Guard.corner Current.bounded_twist) D hT

theorem localize_rows (hD : Bornology.IsBounded D) (hE : IsOpen E) (h : closure D ⊆ E) :
    (observations r U (fun i => sites (a i) D) : Set _) ⊆ Opening.inside r E :=
  localize r hS hQ (Opening.plane r hS hQ (Guard.corner Current.bounded_twist)) hu
    (Guard.corner Current.bounded_twist) (Guard.slit_of_twist Current.bounded_twist) hD hE h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior
end
