module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Assign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! In a separated word the physical small walls are disjoint. This puts every forecast into the same product comparison. -/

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
local notation "l" => (Layout.diameter ρ (Flow.Mark.Book.unit b) v * width L : ℕ)

variable [Fintype κ] [MeasurableSpace A] [MeasurableSingletonClass A]
    {h : Layout.Context K N j B n p R ρ F b ε r} {hi : i ≤ n}

open Magnetic.Word.Geometry (Spaced)

variable (h hi) (hL : (B:ℝ)^n ≤ R.val*width L)
    {w : Word} {x : Fin w.length → Point 2} {E : Set Site}

omit [Fintype κ] [MeasurableSpace A] [MeasurableSingletonClass A] in
include h hi hL in
theorem distinct (hs : Spaced ε x) (hx : ∀ k, radius (x k) ≤ 4)
    (a b₀ : Fin w.length) (hab : a ≠ b₀) :
    Disjoint (TreeJet.Replace.tile (points T x) (fun _ => l) a)
      (TreeJet.Replace.tile (points T x) (fun _ => l) b₀) := by
  have hz := h.plan.zone i hi
  have hd := hz.clear_pair (h.plan.near hi hL (hx a)) (h.plan.near hi hL (hx b₀))
    h.spread (hs a b₀ hab) (hz.smallWall_le L) (hz.smallWall_le L)
  rw [Layout.site,Layout.site,dist_add_left] at hd
  refine Finset.disjoint_left.mpr fun y hy hu => ?_
  have h₁ : dist y (points T x a) ≤ (l:ℝ) := by
    rw [dist_eq_norm]; exact (Block.mem_move_box _ _ _).mp hy
  have h₂ : dist y (points T x b₀) ≤ (l:ℝ) := by
    rw [dist_eq_norm]; exact (Block.mem_move_box _ _ _).mp hu
  change 4*(l:ℝ)+4*(l:ℝ)+2 < dist (points T x a) (points T x b₀) at hd
  rw [dist_comm y] at h₁
  linarith only [h₁,h₂,hd,Nat.cast_nonneg («α» := ℝ) l,
    dist_triangle (points T x a) y (points T x b₀)]

include hi hL in
theorem frame (hr : Ready hν h.interior P N j ρ D η) (hs : Separate b j)
    (a : TreeJet.Entry.Family K j (TreeJet.Entry.cost N j) U E (array m N j p ρ b.unit v w x))
    (he : Spaced ε x) (hx : ∀ k, radius (x k) ≤ 4) (hm : ∀ k, x k ∈ positions b) :
    let g := assign hν K P N j ρ D b p v T
    Frame ν (points T x) (fun _ => l) (source hν b.unit T w) (read a P T g) D η := by
  exact ⟨fun k => assigned h hi hL hr hs (hx k) (hm k) (w.label k) (a.item k).within,
    distinct h hi hL he hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore
end
