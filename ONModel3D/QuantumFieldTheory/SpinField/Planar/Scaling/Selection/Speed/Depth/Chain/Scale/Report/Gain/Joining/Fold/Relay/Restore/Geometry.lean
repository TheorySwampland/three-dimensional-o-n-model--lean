module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Translate the absolute wall separation into the centered product coordinates and fit every inner wall in half the insertion radius. -/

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

variable {h : Layout.Context K N j B n p R ρ F b ε r} {hi : i ≤ n}

open Thermal.Dose.Prediction (Clear)

theorem center_clear {I : Type} [Fintype I] {z : I → Site} {b₀ : I → ℕ} {o : Site}
    (h : Clear (fun i => o+z i) b₀ univ) : Clear z b₀ univ := by
  intro i hi
  exact ⟨(h i hi).1,fun k hk => by simpa only [dist_add_left] using (h i hi).2 k hk⟩

variable (h hi) (hL : (B:ℝ)^n ≤ R.val*width L)
include h hi

theorem small (L : ℕ) : 2 * (Layout.diameter ρ b.unit v * width L) ≤ wall L B R r i := by
  have hz := h.plan.zone i hi
  have ht : 64*Layout.diameter ρ b.unit v ≤ Layout.height R v := by
    refine Nat.le_floor ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left ((Layout.diameter_le ..).trans hz.thin)
      (by norm_num : (0:ℝ) ≤ 64)).trans hz.thick
  have hm := Nat.mul_le_mul_left (width L) ht
  rw [mul_left_comm,mul_comm (width L) (Layout.diameter ρ b.unit v)] at hm
  have := h.plan.fit L i
  omega

include hL

theorem inside (z : κ) (w : (b.inner z).support) (k : Fin w.val.val.length) :
    StatisticalMechanics.move (points T w.val.val.point k) (box l) ⊆ box (M-1) := by
  have hs := h.plan.contained hi hL ((w.val.property k).2.le.trans h.small)
  rw [Layout.site,add_sub_cancel_left] at hs
  exact hs

theorem outside (z : κ) (w : (b.outer z).support) :
    Clear (fun k : Option (Fin w.val.val.length) => k.elim 0 (points T w.val.val.outer))
      (fun k => k.elim M (fun _ => l)) univ := by
  have hv := h.plan.clear hi hL h.spread (h.margin.outer z w)
    w.val.val.outside (fun k => (Flow.Pattern.inverted_high w.val k).2.le)
    (h.plan.wall_pos L hi) le_rfl
  have he : (fun k : Option (Fin w.val.val.length) =>
        k.elim α (Layout.site L p R M ∘ w.val.val.outer)) =
      fun k : Option (Fin w.val.val.length) => α + k.elim 0 (points T w.val.val.outer) := by
    funext k
    cases k with
    | none => exact (add_zero _).symm
    | some _ => rfl
  rw [he] at hv
  exact center_clear hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore
end
