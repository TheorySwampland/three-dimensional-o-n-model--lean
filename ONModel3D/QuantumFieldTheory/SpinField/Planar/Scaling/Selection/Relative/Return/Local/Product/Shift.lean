module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Size

/-! A translation costs one additional spatial weight in the
input. Its position exponent depends only on the output weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Meet.Reading Meet.Reading.Orbit MeasureTheory
open Meet.Reading.Orbit.Insertion (Supported moment)
open Meet.Restart.Layer (atom atom_local atom_norm atom_hasSum shiftMap_apply)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
open Band.Path (amount)
open StatisticalMechanics (move)
open scoped Classical

variable {k p : ℕ}

private def part (v : Model Q Δ m A) (u : Site) (x : regular v.fixed) (j : ℕ) :
    regular v.fixed :=
  ⟨atom v.fixed j u x.val,by
    exact (regular v.fixed).sum_mem fun h _ =>
      (regular v.fixed).smul_mem _ (LocalTest.regular_word v.estimates _ h)⟩

private theorem radius_bound (j : ℕ) (u : Site) (k : ℕ) :
    Orbit.weight k (j + ⌈‖u‖⌉₊) ≤ (‖u‖+2)^k * Orbit.weight k j := by
  unfold Orbit.weight
  rw [← mul_pow,Nat.cast_add]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  nlinarith [Nat.ceil_lt_add_one (norm_nonneg u),Nat.cast_nonneg (α := ℝ) j,norm_nonneg u]

private theorem part_bound (v : Model Q Δ m A) (hp : 2 ≤ p) (u : Site)
    (x : regular v.fixed) (j : ℕ) :
    Moment.size v.fixed k p (part v u x j).val ≤
      (4 * 2^k * (‖u‖+2)^(k+1)) * Moment.price v.fixed (k+1) p x.val j := by
  have hs : Supported (cubes.box (j+⌈‖u‖⌉₊+1)) (part v u x j) := by
    apply atom_local
    intro z hz
    rw [mem_move_box] at hz
    rw [mem_box_norm,Nat.cast_add]
    exact (norm_le_norm_sub_add z u).trans (add_le_add hz (Nat.le_ceil _))
  refine (Insertion.Variation.local_size (m := k) hp hs).trans ?_
  unfold Moment.price moment
  rw [part,atom_norm v.fixed v.homogeneous,
    mul_assoc (4 * 2^k),← mul_assoc ((‖u‖ + 2) ^ (k+1))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (radius_bound ..) lpNorm_nonneg) (by positivity)

variable (v)

theorem shift_size (k : ℕ) (hp : 2 ≤ p) (u : Site)
    (x : regular v.fixed) :
    Moment.size v.fixed k p (S u x).val ≤
      (4 * 2^k * (‖u‖+2)^(k+1)) * Moment.size v.fixed (k+1) p x.val := by
  have hs : HasSum (fun j => (part v u x j).val) (S u x).val :=
    atom_hasSum v.fixed v.homogeneous u x
  have ht := (Moment.total v.fixed (k+1) p hp x).mul_left (4 * 2^k * (‖u‖+2)^(k+1))
  have h : Summable fun j => Moment.size v.fixed k p (part v u x j).val :=
    .of_nonneg_of_le (fun _ => Moment.size_nonneg ..) (part_bound v hp u x) ht.summable
  rw [← hs.tsum_eq,← ht.tsum_eq]
  exact (Letter.Center.Test.sum_le (f := part v u x) hp hs.summable h).trans
    (h.tsum_le_tsum (part_bound v hp u x) ht.summable)

theorem shift_amount (M k : ℕ) (hp : 2 ≤ p) (u : Site)
    (x : Test) :
    amount v M k p (linear (S u) x) ≤
      (4 * 2^k * (‖u‖+2)^(k+1)) * amount v M (k+1) p x := by
  rw [amount,amount,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [term_linear]
  exact shift_size v k hp u _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
