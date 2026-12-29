module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Formal

/-! Multiplication in the all-moment space is bounded in spatially
weighted moments. A pair of slices fits in a box of the sum of
their radii. Finite projections converge in every finite moment. -/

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

open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion (Supported moment moment_product crop crop_close)
open Meet.Reading.Orbit.Moment (price size size_nonneg total)
open LocalTest (times times_comm multiply Strong strong_of_close)
open Letter.Packet (piece piece_local)
open Letter.Packet.Field.Plane (partialSum partial_eq)
open Filter
open scoped Topology

variable (v) {p : ℕ}

private theorem weight_pair (k i j : ℕ) :
    Orbit.weight k (i+j) ≤ Orbit.weight k i * Orbit.weight k j := by
  unfold Orbit.weight
  rw [← mul_pow,Nat.cast_add]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) j)]

private theorem pair_bound (k : ℕ) (hp : 2 ≤ p) (x y : regular v.fixed) (i j : ℕ) :
    size v.fixed k p (times (piece x i) (piece y j)).val ≤
      4*2^k * (price v.fixed (k+1) (2*p) x.val i * price v.fixed (k+1) (2*p) y.val j) := by
  have hx : Supported (cubes.box i) (piece x i) := piece_local x i
  have hy : Supported (cubes.box j) (piece y j) := piece_local y j
  have hs : Supported (cubes.box (i+j+1)) (times (piece x i) (piece y j)) :=
    (hx.mono (cubes.increase (by omega))).times (hy.mono (cubes.increase (by omega)))
  refine (Insertion.Variation.local_size (m := k) hp hs).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (mul_le_mul (weight_pair (k+1) i j) (moment_product ..)
    (Insertion.moment_nonneg ..) (mul_nonneg (zero_le_one.trans (weight_one ..))
      (zero_le_one.trans (weight_one ..)))).trans_eq ?_
  exact mul_mul_mul_comm _ _ _ _
private theorem finite_bound (k : ℕ) (hp : 2 ≤ p) (x y : regular v.fixed) (n : ℕ) :
    size v.fixed k p (times (partialSum v x n) (partialSum v y n)).val ≤
      4*2^k * (size v.fixed (k+1) (2*p) x.val * size v.fixed (k+1) (2*p) y.val) := by
  let H := range (n+1)
  let f (i j : ℕ) := times (piece x i) (piece y j)
  have he : times (partialSum v x n) (partialSum v y n) = ∑ i ∈ H, ∑ j ∈ H, f i j := by
    rw [times_comm]
    change multiply (partialSum v y n) (∑ i ∈ H, piece x i) = _
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    change times (partialSum v y n) (piece x i) = _
    rw [times_comm]
    exact map_sum (multiply (piece x i)) (fun j => piece y j) H
  let F (z : regular v.fixed) := price v.fixed (k+1) (2*p) z.val
  have hb (z : regular v.fixed) : ∑ i ∈ H, F z i ≤ size v.fixed (k+1) (2*p) z.val :=
    (total v.fixed (k+1) (2*p) (by omega) z).summable.sum_le_tsum H
      (fun _ _ => Moment.price_nonneg ..)
  rw [he]
  refine (Band.Path.size_sum (v := v) H _ k hp).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul (hb x) (hb y) (sum_nonneg fun _ _ => Moment.price_nonneg ..)
      (size_nonneg ..)) (by positivity))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun i _ => (Band.Path.size_sum (v := v) H _ k hp).trans ?_
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun j _ => pair_bound v k hp x y i j

theorem times_size (k : ℕ) (hp : 2 ≤ p) (x y : regular v.fixed) :
    size v.fixed k p (times x y).val ≤
      4*2^k * (size v.fixed (k+1) (2*p) x.val * size v.fixed (k+1) (2*p) y.val) := by
  have hs (z : regular v.fixed) : Strong v.fixed (fun n => partialSum v z (n+1)) z := by
    have he (n) : partialSum v z (n+1) = crop v.fixed n z := Subtype.ext (partial_eq v z _)
    simp_rw [he]
    exact strong_of_close (crop_close v.fixed z (D := 1)
      (.of_forall fun n => by simp)) (Strong.fixed z)
  have ht := ((hs x).product (hs y)).hilbert
  refine le_of_tendsto' (total v.fixed k p hp (times x y)).tendsto_sum_nat fun N => ?_
  let P (g : Hilbert v.q) := ∑ i ∈ range N, price v.fixed k p g i
  have hP : Continuous P :=
    continuous_finsetSum _ fun i _ => Moment.continuous_price v.fixed i k p (by omega)
  refine le_of_tendsto' ((hP.tendsto _).comp ht) fun n => ?_
  exact ((total v.fixed k p hp _).summable.sum_le_tsum (range N)
    (fun i _ => Moment.price_nonneg ..)).trans (finite_bound v k hp x y (n+1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
