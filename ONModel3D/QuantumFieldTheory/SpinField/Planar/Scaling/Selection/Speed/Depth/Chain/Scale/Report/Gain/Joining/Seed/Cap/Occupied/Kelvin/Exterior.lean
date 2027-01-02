module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Decode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Polynomial

/-! The two arrays of ordinary scalar tests and inverted tests are the two actual compact observations on the original field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin

open MeasureTheory Critical Network Network.Flow
open Finset hiding fold
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block)
open Precision.Visit (vacant vacant_integral)
open Letter.Period.Magnetic.Initial (Separate)
open Letter.Period.Magnetic.Initial.Window (block emit fold fold_mul recursive OnPoints)
open Network.Flow.Slot (Mass)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u q b : ℝ} {n k : ℕ}
    {θ : Wide} {Δ : ℝ} (c : Point 2) (r : Spacing)
    {g : Letter.Period.Magnetic.Initial.Layout F u q}
    {K : Interaction.Kernel 2}
    {M : Letter.Period.Magnetic.Placement.Layout F u b n}
    {H : Letter.Period.Magnetic.Placement.Layout F u b k}
local notation "Poly" => Letter.Period.Magnetic.Initial.Polynomial q
local notation "Sample" => Letter.Period.Magnetic.Initial.Sample
local notation "physical" => Mobius.Table.value K
local notation "shifted" => opposite c r Δ

variable {m R N : ℕ} {v : Site} {B : ℝ}
    (hM : Occupied.Exterior.Inside (Mirror.exterior m R v N) B M)
    (hH : Occupied.Exterior.Inside (Mirror.exterior m R v N) B H)
    (hq : q ≤ u)
local notation "c₀" => anchor v N
local notation "r₀" => size m R N

open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Multiple.Expansion.Window (placeTest_support)
open Letter.Period.Magnetic.Initial.Window (compact)

theorem anchor_outside (m R : ℕ) (v : Site) (N : ℕ) :
    anchor v N ∉ Mirror.exterior m R v N := by
  let s := Square.size (m+R+1)
  change ¬ 2*(width s:ℝ) ≤ ‖(width N:ℝ) • anchor v N - Stress.Fixed.Construction.Mesh.Root.embed v‖
  rw [anchor,smul_inv_smul₀ (Nat.cast_pos.mpr (width_pos _) : (0:ℝ) < width N).ne',
    sub_self,norm_zero]
  exact not_le.mpr (mul_pos zero_lt_two (Nat.cast_pos.mpr (width_pos s)))

include hM hq in
theorem tested_clear (p : Fin n → Poly) (Δ : ℝ) (i : Fin n) :
    Clear c₀ (tested Δ M p i) := by
  refine ⟨(Letter.Period.Magnetic.Initial.Window.compact (p i)).place Δ (M.scale i) (M.center i),fun j hj => ?_⟩
  obtain ⟨y,hy,he⟩ := placeTest_support Δ (M.scale i) (M.center i) (Letter.Period.Magnetic.Initial.Window.compact (p i) j) hj
  apply anchor_outside m R v N
  apply hM.points i
  rw [← he,add_sub_cancel_right,norm_smul_of_nonneg (M.scale i).property.le]
  exact mul_le_mul_of_nonneg_left
    ((mem_closedBall_zero_iff.mp ((p i).support _ hy)).trans hq) (M.scale i).property.le

theorem original (p : Fin n → Poly) (Δ : ℝ) (ω : Field 2) :
    Mirror.polynomial Δ hM hq p (Mirror.record Δ m R v N ω) =
      ∏ i, (tested Δ M p i).value ω := by
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  exact Mirror.value_record ..

theorem reversed (p : Fin n → Poly) (Δ : ℝ) (ω : Field 2) :
    Mirror.polynomial Δ hM hq p (Mirror.other Δ m R v N ω) =
      ∏ i, (inverted c₀ r₀ Δ (tested Δ M p i)).value ω := by
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  exact read_other m R v N Δ ((p i).color j) ((tested Δ M p i).f j)
    (Mirror.component Δ hM hq p i j) rfl ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
