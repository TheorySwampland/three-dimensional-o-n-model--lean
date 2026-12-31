module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Actual
import Mathlib.Tactic.Positivity

/-! For fixed displacement, eventual separation of a shrunken
template justifies the change of scale. All finite reading
hypotheses of the translation argument then follow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph

open Network Network.Flow
open Network.Flow.Mark
open Network.Flow.Slot (ValidLocal)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open QFTInfra.Foundation (Point radius)
open Mobius.Table (Kit tree run kids_eq zoom stretch)
open Diagram.Forest (subtree children child_subtree_card_lt)
open Finset
open scoped Classical

variable {κ : Type} [Fintype κ] {K : Kernel 2} {Δ A B u : ℝ} {k : Kit κ}
    {F : Frame κ} {w : Flow.Family}

open Network.Flow.Slot (Room Local Mass Placement armLabel)
open Calibration
open Letter.Period.Magnetic.Placement (translate marks_shift)
variable {a γ : ℝ} {η : Wide} {S : Local F u → Prop} {x : Mass F u} {X : Mobius.Table}
    {h : Room F u η γ} {p : Placement F u}


open Stress (magneticExtension)
open Stress.Insertion.Radial (Space UnitRadius)
open Joint.Change (exterior)
open Mobius.Table (act state)
open Network.Flow.Slot (Block)

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {m : High.Panel h p (Space (magneticExtension K) Δ) U}

open Filter
open Mobius.Table (zoom_zero zoom_zoom)
open Stress.Insertion.Radial (UnitRadius)
open scoped Topology

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem displaced_step (F : Frame κ) (z : Point 2) (n : ℕ) (T : Mobius.Table) :
    zoom Δ (F.ratio.val⁻¹ • z) 1 ((unitStep F Δ^(n+1)) T) =
      unitStep F Δ (zoom Δ z 1 ((unitStep F Δ^n) T)) := by
  rw [pow_succ',mul_apply_eq_comp]
  let X := ((unitStep F Δ)^n) T
  let q := F.ratio.val⁻¹
  have hq : 0 < q := inv_pos.mpr F.ratio.property
  change zoom Δ (q • z) 1 (stretch Δ q X) = stretch Δ q (zoom Δ z 1 X)
  rw [← zoom_zero,zoom_zoom Δ _ _ one_pos hq,zoom_zoom Δ _ _ hq one_pos,smul_zero,
    add_zero,zero_add,one_mul,mul_one]

namespace Model

variable (v : Model m k)
include v

theorem finite : Shift.FiniteRead m := by
  refine ⟨fun _ hn => v.origin hn,fun _ hn => v.continuous_sample hn,?_⟩
  intro z hz
  have ht : UnitRadius F.ratio.val⁻¹ := ⟨inv_pos.mpr F.ratio.property,
    inv_le_one_of_one_le₀ F.ratio_ge⟩
  have hz' : ‖F.ratio.val⁻¹ • z‖ ≤ 1/6 := by
    rw [norm_smul_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz
  have ha := eventually_shift (Δ := Δ) h.fit hz
  have hb := (tendsto_add_atTop_nat 1).eventually (eventually_shift (Δ := Δ) h.fit hz')
  filter_upwards [ha,hb,eventually_ne_atTop 0] with n h₁ h₂ hn x
  have hu := h₁ _ (v.clean x)
  rw [v.sample (Nat.succ_ne_zero n) hz' x (h₂ _ (v.clean x)),v.sample hn hz x hu,
    displaced_step]
  have he := through (m := m) (state K Δ (zoom Δ z 1 ((unitStep F Δ^n) (seed m k x)))) 1
  rw [pow_one,v.radial] at he
  rw [← he]
  exact congrArg m.π (Mobius.Table.state_stretch v.geometry.conformal v.geometry.bounded ht hu)

end Model
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph
end
