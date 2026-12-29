module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Finish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Bulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Between five halves and three the reflected plane identity still
excludes a zero root gradient. The half-space reading and the two
errors are compared at the exponent of the leading vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading Finset
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point radius)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Observation Outer)
open Letter.Packet.Field.Plane (Tangent site lift lift_norm atSite atSite_pair pair bulk bulk_val
  Affordable energy_area backward opposite error forecast forecast_norm negative)
open Annulus.Symmetry (mem_eigen)
open LocalTest (regular)
open NonGaussian (betaChi)
open Meet.Restart.Layer (gradient)
open scoped Topology RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z : space Q Δ}

theorem Leading.affordable (h : Leading v x d z) (h₀ : 5/2 < d) (hd : d < 3)
    (he : Outer v) (hj : Joint Q) (a : Observation v d z)
    (hz : gradient v.homogeneous v.estimates 0 x = 0) : Affordable v x := by
  have hp : 0 ≤ d := by linarith only [h₀]
  obtain ⟨C,hC,hc⟩ := h.decay hp hd he hj a
  obtain ⟨h₁,h₂,h₃⟩ := transfer_low (p := 2*d) (by linarith only [h₀])
    (h.zero (by linarith only [h₀]) hd he hj a hz) hC hc
  unfold Affordable
  simp only [bulk_val]
  exact energy_area (F := fun j y => (atSite v x j y).val)
    (f := fun j y => pair v x x (site j y)) (atSite_pair v x) h₁ h₂ h₃

theorem Leading.half (h : Leading v x d z) (h₀ : 1 < d) (hj : Joint Q)
    (a : Observation v d z) (hn : z ≠ 0) :
    ∃ K > (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 4*t ≤ L → ∀ᶠ M in atTop,
      K*(t:ℝ)^(3-2*d) ≤ ⟪lift v (Field.Plane.row M (backward v x L)).val,
        Field.Plane.row M (face v.system hj z t)⟫ := by
  have hs := signal_low hj a (by linarith only [h₀]) h.mode h.lowest x
  rw [h.read h.mode a,real_inner_self_eq_norm_sq] at hs
  obtain ⟨K,hK,hb⟩ := strip_low (p := 2*d) (f := probe hj v z x) (by linarith only [h₀])
    (show 0 < ‖z‖^2 by positivity) hs
  refine ⟨K/2,half_pos hK,?_⟩
  filter_upwards [hb,eventually_gt_atTop (0:ℕ)] with t ht ht' L hL
  have hk := mul_lt_mul_of_pos_right (half_lt_self hK)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht' : 0 < (t:ℝ)) (3-2*d))
  exact ((backward_limit hj v _ _ ht.1 L).eventually
    (lt_mem_nhds (hk.trans_le (ht.2 L hL)))).mono fun _ hM => hM.le

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem Leading.flat (h : Leading v x d z) (h₀ : 2 < d)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hj : Joint Q) (a : Observation v d z)
    (hf : Affordable v x) : z = 0 := by
  by_contra hn
  have h₁ : 1 < d := by linarith only [h₀]
  have hm := mem_eigen.mp h.mode.1
  obtain ⟨K,hK,hk⟩ := h.half h₁ hj a hn
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := horizontal_low hj h₁ h.low hm h.lowest v.system
  obtain ⟨D,hD,hd'⟩ := opposite_low hj h₁ h.low hm h.lowest h.symmetric
  obtain ⟨η,hη,E,hE,he'⟩ := error_low hj h₀
    (spare v hj hν hS hp hQ h₁.le h.low h.mode h.lowest h.symmetric)
  let C := A+B+D+E
  refine disproof (K := K) (C := C) (η := η) (s := 3-2*d) hK hη ?_
  filter_upwards [hk,he',eventually_ge_atTop 2] with t h₂ h₃ ht
  intro L hL
  have ht₁ : 1 ≤ t := by omega
  obtain ⟨M,hM,hb₁,hM',ho⟩ := ((h₂ L hL).and ((ha L (by omega)).and
    ((h₃ L).and (hd' t ht₁ L)))).exists
  have ht₀ : 0 < (t:ℝ) := Nat.cast_pos.mpr ht₁
  have hA' : A ≤ C := by unfold C; linarith only [hB,hD,hE]
  have hB' : B ≤ C := by unfold C; linarith only [hA,hD,hE]
  have hD' : D ≤ C := by unfold C; linarith only [hA,hB,hE]
  have hE' : E ≤ C := by unfold C; linarith only [hA,hB,hD]
  have hr : |⟪forecast Q (lift v (bulk v x L M).val),
      Field.Plane.row M (face v.system hj z t)⟫| ≤ C * Real.sqrt (C/(L:ℝ)) := by
    rw [← Real.norm_eq_abs,mul_comm]
    refine (norm_inner_le_norm ..).trans (mul_le_mul ?_ ((hb t M).trans hB')
      (norm_nonneg _) (Real.sqrt_nonneg _))
    refine (forecast_norm _).trans ((lift_norm v _).trans (Real.le_sqrt_of_sq_le ?_))
    exact hb₁.trans (div_le_div_of_nonneg_right hA' (Nat.cast_nonneg L))
  have hs := Field.Plane.balance v hν hS hp hQ h.symmetric (face_upper v.system hj z ht) L M
  have h₄ : |⟪lift v (Field.Plane.row M (opposite v x L)).val,
      Field.Plane.row M (face v.system hj z t)⟫| ≤ C*(t:ℝ)^(3-2*d-1) := by
    rw [show 3-2*d-1 = 2-2*d by ring]
    exact ho.trans (mul_le_mul_of_nonneg_right hD' (Real.rpow_nonneg ht₀.le _))
  have h₅ := hM'.trans (mul_le_mul_of_nonneg_right hE' (Real.rpow_nonneg ht₀.le _))
  have h₆ := (abs_le.mp hr).2
  have h₇ := (abs_le.mp h₅).1
  have h₈ := le_abs_self ⟪lift v (Field.Plane.row M (opposite v x L)).val,
      Field.Plane.row M (face v.system hj z t)⟫
  have h₉ := (abs_nonneg _).trans hr
  have h₁₀ := (abs_nonneg _).trans h₅
  linarith only [hs,hM,h₄,h₆,h₇,h₈,h₉,h₁₀]

theorem Leading.upper (h : Leading v x d z) (h₀ : 5/2 < d) (hd : d < 3)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Outer v) (hj : Joint Q) (a : Observation v d z)
    (hz : gradient v.homogeneous v.estimates 0 x = 0) : z = 0 :=
  h.flat (by linarith only [h₀]) hν hS hp hQ hj a (h.affordable h₀ hd he hj a hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
