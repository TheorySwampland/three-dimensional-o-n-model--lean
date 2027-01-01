module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Multi
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Pattern
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Place a tiny translated copy of the unit reader at each leg.
The whole configuration remains near the prescribed regular word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Letter.Period.Magnetic
open Filter MeasureTheory
open scoped Topology Classical

namespace Column

variable {Ω Λ E G : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network.Flow Network.Flow.Slot Calibration.High Acceleration
open Network.Eliminate (low)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "L" => low Q Δ p

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mobius (Inner)
open Mobius.Table (Clean Converges state monic)
open Equator.Rigid (normalizedKernel)
open Stress.Geometry (continuous_radius)

variable {n : ℕ}

local notation "K" => normalizedKernel Q
local notation "R" => QFTInfra.Foundation.radius

open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Points)
open Finset

variable (t : Kit X.F u Δ η)


abbrev Tray (n : ℕ) := Letter.Period.Magnetic.Placement.Layout X.F u u n

def location (B : Tray X n) (x : Fin n → Points 1) (i : Fin n) :=
  (B.scale i).val • x i 0 + B.center i

theorem boxes {x : Fin n → Point 2} (hx : regular X x)
    {S : Set (Fin n → Point 2)} (hs : S ∈ 𝓝 x) :
    ∃ B : Tray X n, ∀ y : Fin n → Points 1, (∀ i, Good t.q (y i)) →
      location X B y ∈ S := by
  obtain ⟨ε,hε,hδ⟩ := Metric.mem_nhds_iff.mp hs
  have hq : t.q ≤ u := (lt_add_of_pos_right _ (mul_pos
    (zero_lt_one.trans_le t.layout.protect) t.layout.pos)).le.trans t.layout.room.le
  have ht : Tendsto (fun k => (Slot.scale X.F k).val * u) atTop (𝓝 0) := by
    have hi := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr X.F.ratio.property.le)
      (inv_lt_one_of_one_lt₀ X.large)
    simpa only [Slot.scale_val,inv_pow,zero_mul] using hi.mul_const u
  have hi (i : Fin n) : ∀ᶠ k in atTop, ‖x i‖ + (Slot.scale X.F k).val * u ≤ u := by
    have hh := (ht.const_add ‖x i‖)
    rw [add_zero] at hh
    exact hh.eventually_le_const ((lt_add_of_pos_right _
      (mul_pos (zero_lt_one.trans_le X.h.fit.one) X.F.ends.unit.property)).trans (hx.2.1 i))
  have hp (i j : Fin n) : ∀ᶠ k in atTop, i ≠ j →
      (Slot.scale X.F k).val*u + (Slot.scale X.F k).val*u ≤ ‖x i - x j‖ := by
    by_cases h : i = j
    · exact .of_forall fun _ h' => (h' h).elim
    have hh := ht.add ht
    rw [zero_add] at hh
    exact (hh.eventually_le_const (norm_pos_iff.mpr
      (sub_ne_zero.mpr ((distinct X hx).ne h)))).mono fun _ he _ => he
  obtain ⟨k,hk,hi',hp'⟩ := ((ht.eventually_lt_const hε).and ((eventually_all.mpr hi).and
    (eventually_all.mpr fun i => eventually_all.mpr (hp i)))).exists
  refine ⟨⟨x,fun _ => Slot.scale X.F k,fun _ => Slot.scale_le_one _ _,
    fun _ => ⟨_,Slot.scale_lattice _ _⟩,hi',hp'⟩,fun y hy => hδ ?_⟩
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hε]
  intro i
  change ‖(Slot.scale X.F k).val • y i 0 + x i - x i‖ < ε
  rw [add_sub_cancel_right,norm_smul_of_nonneg (Slot.scale X.F k).property.le]
  exact (mul_le_mul_of_nonneg_left (((hy i 0).1).trans hq)
    (Slot.scale X.F k).property.le).trans_lt hk

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
