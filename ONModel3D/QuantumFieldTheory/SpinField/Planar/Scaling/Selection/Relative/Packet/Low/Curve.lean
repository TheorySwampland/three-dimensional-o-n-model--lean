module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Bend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Bulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Between three halves and five halves the sums over parallel
planes decay no faster than the inverse cube. Positivity of the
triangular energies then excludes a nonzero leading vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading Finset
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Observation Outer)
open Letter.Packet.Field.Plane (pair cross area square support atSite atSite_pair site siteEquiv
  site_norm site_head Tangent)
open LocalTest (regular)
open Meet.Restart.Layer (region gradient shiftMap shiftMap_add shift_preserves)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Topology RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z : space Q Δ}

theorem plane_positive (v : Model Q Δ m A) (x : regular v.fixed)
    (hs : ∀ j : ℤ, Summable fun y : Tangent => pair v x x (site j y)) (L : ℕ) :
    0 ≤ ∑ m ∈ support L, ∑ n ∈ support L,
      Field.Plane.weight L m * Field.Plane.weight L n * cross (pair v x x) (m-n) := by
  let F := fun (j : ℤ) (y : Tangent) => (atSite v x j y).val
  have ht := tendsto_finsetSum (support L) fun m _ =>
    tendsto_finsetSum (support L) fun n _ =>
      (area (F := F m) (G := F n) (hs (m-n)) (atSite_pair v x m n)).const_mul
        (Field.Plane.weight L m * Field.Plane.weight L n)
  refine ge_of_tendsto' ht fun M => ?_
  have h := real_inner_self_nonneg (x := ∑ m ∈ support L, Field.Plane.weight L m • Field.Plane.row M (F m))
  rw [sum_inner] at h
  simp only [inner_sum,real_inner_smul_left] at h
  simpa only [real_inner_smul_right,mul_assoc] using h

theorem Leading.curve (h : Leading v x d z) (h₀ : 3/2 < d) (hd : d ≤ 5/2)
    (he : Outer v) (hj : Joint Q) (a : Observation v d z)
    (hz : gradient v.homogeneous v.estimates 0 x = 0) : z = 0 := by
  by_contra hn
  have hp : 0 ≤ d := by linarith only [h₀]
  have hd' : d < 3 := by linarith only [hd]
  have ht := h.zero h₀ hd' he hj a hz
  have hs : HasSum (fun u : ℤ × Tangent => pair v x x (site u.1 u.2)) 0 :=
    siteEquiv.hasSum_iff.mpr ht
  have hr (j : ℤ) : Summable fun y : Tangent => pair v x x (site j y) := hs.summable.prod_factor j
  have hc : HasSum (cross (pair v x x)) 0 := hs.prod_fiberwise fun j => (hr j).hasSum
  obtain ⟨c,hc₀,hl⟩ := h.positive hp hd' he hj a hn
  let V := (eventually_cofinite.mp hl).toFinset
  let K : ℕ := (∑ i ∈ V, (i 0).natAbs) + 1
  have hk {j : ℤ} (hj' : (K:ℤ) ≤ |j|) (y : Tangent) :
      c * (1+‖site j y‖)^(-(2*d)) ≤ pair v x x (site j y) := by
    by_contra hh
    have hi : site j y ∈ V := by
      simp only [V,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
      exact hh
    have hb := single_le_sum (f := fun i : Site => (i 0).natAbs) (fun _ _ => Nat.zero_le _) hi
    simp only [site_head] at hb
    have : (K:ℤ) ≤ j.natAbs := by rwa [Int.natCast_natAbs]
    omega
  refine bend hc (fun L _ => plane_positive v x hr L) (a := c/32) (by positivity)
    (K := K) (by omega) fun j hj' => ?_
  have hj₁ : (1:ℝ) ≤ |(j:ℝ)| := by
    have : (1:ℤ) ≤ |j| := by omega
    exact_mod_cast this
  let t := |(j:ℝ)|
  have ht₀ : 0 < t := zero_lt_one.trans_le hj₁
  let W : Finset Tangent := Fintype.piFinset fun _ => Icc (-|j|) |j|
  have hcard : t^2 ≤ (W.card:ℝ) := by
    have hq : (W.card:ℤ) = (2*|j|+1)^2 := by
      rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Int.card_Icc,
        Nat.cast_pow,Int.toNat_of_nonneg (by have := abs_nonneg j; omega)]
      ring
    have hq' : (W.card:ℝ) = (2*t+1)^2 := by
      have := congrArg (Int.cast : ℤ → ℝ) hq
      push_cast at this
      exact this
    rw [hq']
    exact pow_le_pow_left₀ ht₀.le (by linarith only [ht₀]) 2
  have hb : ∀ y ∈ W, c*((1+t)^5)⁻¹ ≤ pair v x x (site j y) := by
    intro y hy
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc₀.le) (hk hj' y)
    have hny : ‖site j y‖ ≤ t := by
      rw [site_norm]
      refine max_le (Int.norm_eq_abs j).le
        ((pi_norm_le_iff_of_nonneg ht₀.le).mpr fun i => ?_)
      have hi := mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
      rw [Int.norm_eq_abs]
      have : |y i| ≤ |j| := abs_le.mpr hi
      change |(y i:ℝ)| ≤ |(j:ℝ)|
      exact_mod_cast this
    rw [Real.rpow_neg (by positivity)]
    refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) ?_
    refine (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _))
      (show 2*d ≤ ((5:ℕ):ℝ) by push_cast; linarith only [hd])).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hny]) 5
  have hn' (y : Tangent) : 0 ≤ pair v x x (site j y) :=
    (mul_nonneg hc₀.le (Real.rpow_nonneg (by positivity) _)).trans (hk hj' y)
  refine le_trans ?_ ((hr j).sum_le_tsum W fun y _ => hn' y)
  refine le_trans ?_ (card_nsmul_le_sum W _ _ hb)
  rw [nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (by positivity))
  have h₅ : (1+t)^5 ≤ 32*t^5 := by
    refine (pow_le_pow_left₀ (by positivity) (show 1+t ≤ 2*t by linarith only [hj₁]) 5).trans_eq ?_
    ring
  change c/32/t^3 ≤ _
  rw [← mul_assoc,← div_eq_mul_inv,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left h₅ hc₀.le).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
