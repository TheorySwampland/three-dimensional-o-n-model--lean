module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Protection

/-! Local support converts polynomial moment bounds into
weighted seminorm bounds. The conversion does not depend on the
size of the alphabet of the moving observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ}
    {Q : FieldLaw 2} {Δ : ℝ} {v : Letter.Packet.Field.Model Q Δ m A}
    {L : Module.Dual ℝ (regular v.fixed)}
open Moment (size size_nonneg)
open Insertion (crop crop_supported)
local notation "X" => regular v.fixed
local notation "V" => table v.estimates L

open Reference.Action.Series
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Magnetic.Word.Density (weight_nonneg weight_mul)


open Insertion (Close)
open Insertion.Variation (local_size)
variable {f g : ℕ → regular v.fixed}

private theorem extend {a : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C) (d : ℕ)
    (h : ∀ᶠ n in atTop, a n ≤ C * stageWeight d n) :
    Density.Polynomial id a := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp h
  obtain ⟨B,hB⟩ := ((range j).finite_toSet.image a).bddAbove
  refine ⟨max C B,hc.trans (le_max_left ..),d,fun n => ?_⟩
  rcases le_or_gt j n with hn | hn
  · exact (hj n hn).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (weight_nonneg ..))
  exact ((hB (Set.mem_image_of_mem a (show n ∈ (range j : Set ℕ) from mem_range.mpr hn))).trans
    (le_max_right ..)).trans (le_mul_of_one_le_right (hc.trans (le_max_left ..)) (weight_one ..))

theorem Tame.local_bound {a : ℕ} (hf : Moderate f) (hs : ∀ n, Supported (box (a*n)) (f n)) :
    Tame v f := by
  intro k p hp
  obtain ⟨d,C,hC,h⟩ := hf p hp
  refine extend (show 0 ≤ 4 * 2^k * ((a+1:ℝ)^(k+1) * C) by positivity) (k+1+d) ?_
  filter_upwards [h] with n hn
  have hw : stageWeight (k+1) (a*n) ≤ (a+1:ℝ)^(k+1) * stageWeight (k+1) n := by
    unfold stageWeight
    rw [← mul_pow,Nat.cast_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) n]) _
  refine (local_size (m := k) hp (show Supported (cubes.box (a*n+1)) (f n) from hs n)).trans ?_
  rw [weight_mul (k+1),mul_assoc (4 * 2^k),mul_mul_mul_comm ((a+1:ℝ)^(k+1)) C]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hw hn (moment_nonneg ..)
    (mul_nonneg (by positivity) (weight_nonneg ..))) (by positivity)

theorem Tame.moderate (hf : Tame v f) : Moderate f :=
  reindex (u := id) (fun _ => le_rfl) hf

theorem Tame.sub (hf : Tame v f) (hg : Tame v g) : Tame v (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.negative

theorem Tame.projected (hf : Tame v f) : Tame v (fun n => Exterior.projection v n n (f n)) := by
  refine Tame.local_bound (a := 4) ?_ (fun n => (project_local _ _).mono sdiff_subset)
  intro p hp
  obtain ⟨d,C,hC,h⟩ := hf.moderate p hp
  exact ⟨d,C,hC,h.mono fun n hn => (project_moment v (by omega : 1 ≤ p) n n (f n)).trans hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
