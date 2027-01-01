module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Original

/-! Select a bounded reading for every label at this scale. At each template site it is the forecast of the corresponding physical displaced spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore

set_option maxHeartbeats 1700000

open Critical Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Recovery.Letter (Sensor)
open QFTInfra.Foundation (Point radius)
open Network
open Network.Eliminate (sampleMesh)
open Network.Flow.Mark (Book)
open Stress.Insertion.Radial (Word)
open TreeJet.Replace (Frame localize)
open Layout (Readout level wall array batch mark point)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {m N j B n i L : ℕ} {p : Site} {R ρ τ r s : Spacing} {ε D η : ℝ}
    {A κ : Type} [Fintype A] {K : Channel (width m) A}
    {P : Sensor A 0 L} {b : Book κ} {F : Flow.Frame κ}
    {g : Readout A ℝ m N j ρ}
local notation "U" => Layout.domain m j
local notation "v" => Layout.level (Flow.Frame.ratio F) r i
local notation "M" => wall L B R r i
local notation "T" => sampleMesh R M
local notation "α" => center 0 L p
local notation "l" => Layout.diameter ρ (Flow.Mark.Book.unit b) v * width L

variable [Fintype κ] [MeasurableSpace A] [MeasurableSingletonClass A]
    {h : Layout.Context K N j B n p R ρ F b ε r} {hi : i ≤ n}

def assign (hν : IsFreeBoundaryState betaChi ν)
    (K : Channel (width m) A) (P : Sensor A 0 L) (N j : ℕ) (ρ : Spacing) (D : ℝ)
    (b : Book κ) (p : Site) (r s : Spacing) : Readout A ℝ m N j ρ :=
  fun a =>
    if e : TreeJet.Entry.support K (TreeJet.Layout.sensor m N ρ j a) ⊆ Layout.domain m j then
      let y := center 0 L p + Collision.cell s (location b p r a.1)
      let f := reading hν P e (Identify.leg_mesh s b.unit) y
      if ∀ u, |f u| ≤ D then f else 0
    else 0

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem assign_cap (hν : IsFreeBoundaryState betaChi ν)
    (K : Channel (width m) A) (P : Sensor A 0 L) (N j : ℕ) (ρ : Spacing) (hD : 0 ≤ D)
    (b : Book κ) (p : Site) (r s : Spacing) :
    ∀ a u, |assign hν K P N j ρ D b p r s a u| ≤ D := by
  intro a u
  unfold assign
  split
  · dsimp only
    split
    · rename_i hh; exact hh _
    simpa only [Pi.zero_apply,abs_zero]
  simpa only [Pi.zero_apply,abs_zero]

variable (h hi)

include hi in
theorem assigned (hL : (B:ℝ)^n ≤ R.val*width L)
    (hr : Ready hν h.interior P N j ρ D η) (hs : Separate b j)
    {x : Point 2} (hx : radius x ≤ 4) (hm : x ∈ positions b) (k : Fin 2)
    (e : TreeJet.Entry.support K (TreeJet.Layout.sensor m N ρ j (mark p b.unit v x k)) ⊆ U) :
    let g := assign hν K P N j ρ D b p v T
    TreeJet.Replace.Leg ν (TreeJet.Thick.origin hν (Identify.leg_mesh T b.unit) k)
      ((TreeJet.Entry.sample K _ e).shifted P (α + Collision.cell T x)
        (g (mark p b.unit v x k))) l D η := by
  have hz := h.plan.zone i hi
  obtain ⟨hf,hg⟩ := leg (a := mark p b.unit v x k) hr (hz.foot hx) e (h.plan.site_error hi hL hx)
    (h.plan.unit_error hi hL x k)
  have hu : (mark p b.unit v x k).1 = point p v x := rfl
  dsimp only
  rw [assign,dite_eq_left e]
  dsimp only
  rw [hu,locate hs hz hm,ite_eq_left hf]
  exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore
end
