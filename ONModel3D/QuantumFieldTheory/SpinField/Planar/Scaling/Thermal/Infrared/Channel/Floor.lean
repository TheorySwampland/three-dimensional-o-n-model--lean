module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.State

/-! The threshold in the singlet is measured by the centered antipodal
pair alone. The two-leg Wick bound supplies the other thresholds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel

open Critical
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Filter MeasureTheory Stress Stress.Geometry
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit position position_radius
  antipodal vacuum order doublet shot)
open Crossing.Mobius (frame point point_injective Interior)
open Trigonometric (Equivariant)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t s e : ℝ} {x : Point 2} {z : ℂ} {P : FieldLaw 2}
    {S : LatticeFamily}

/-- No singlet weight is seen by the centered trace strictly below e. -/
def Floor (K : Kernel 2) (Δ e : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ p < e,
    shot K Δ t unitAxis ∈ (Radial.Band (magneticExtension K) Δ p)ᗮ

def level (Δ e : ℝ) : Label → ℝ
  | .singlet => e
  | _ => 2*Δ

variable (h : Dose.Leg.Geometry K Δ) (hv : Pair.UnitVacuum K Δ) (hs : Sphere.Separated K Δ)
include h hv hs

theorem orthogonal {p : ℝ} (hp : p < 2*Δ) {u : Magnetic K Δ}
    (hu : u ∈ Pair.centered K Δ) : u ∈ (Radial.Band (magneticExtension K) Δ p)ᗮ := by
  have hm := Energy.cut_invariant h.conformal h.bounded p (Pair.centered_closed K Δ)
    (fun _ ht _ hx => Pair.flow_centered h ht hx) hu
  have he := Pair.empty h hv hs hp (Energy.cut_mem h.conformal h.bounded p u) hm
  have hh := Energy.cut_perp h.conformal h.bounded p u
  rwa [he,sub_zero] at hh

theorem floor (he : e ≤ 2*Δ) : Floor K Δ e := by
  intro t ht ht' p hp
  rw [shot_eq K Δ ht axis_unit]
  exact orthogonal h hv hs (hp.trans_le he) (vector_centered h ht ht' hv axis_unit _)

theorem family (hΔ : 1/2 ≤ Δ) (he : Floor K Δ e) (ht : 0 < t) (ht' : t < 1)
    (l : Label) :
    Energy.Family (Pair.centered K Δ) (fun x => vector K Δ t x l) (level Δ e l) := by
  refine ⟨Pair.centered_closed K Δ,fun _ hr _ hx => Pair.flow_centered h hr hx,
    Pair.sector h hv hs hΔ,vector_frame h ht ht' l,fun _ hx => vector_centered h ht ht' hv hx l,
    fun p hp => ?_⟩
  cases l with
  | singlet => rw [← shot_eq K Δ ht axis_unit]; exact he _ ht ht' _ hp
  | _ => exact orthogonal h hv hs hp (vector_centered h ht ht' hv axis_unit _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
