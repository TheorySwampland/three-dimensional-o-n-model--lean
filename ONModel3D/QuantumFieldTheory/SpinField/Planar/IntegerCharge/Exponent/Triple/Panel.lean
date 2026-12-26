module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch.Exchange

/-! The short dipole supplies a uniform gain before the remote
labels are chosen. The reverse exchange retains the actual charge
at the mark, including when the two remote labels coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

open NonGaussian Scaling.Collision Split Filter
open Fusion (Slope)
open Fusion.Estimate.Patch (determinant gain_at boxes)
open NearLeg (factor factor_pos)
open Threshold (twoPoint_nonneg)

variable {ν : State} {ρ : Slope} {K L : ℝ} {i j d : ℕ} {x t u v y : Site}

private theorem gain (hν : IsFreeBoundaryState betaChi ν) (hK : 0 < K)
    (h : Frame ρ ν K i j x t L) (hu : u ∈ box (4*2^i)) (hy : y ∈ box (4*2^i))
    (huv : ((2^i:ℕ):ℝ) ≤ dist v u)
    (hg : K^2 * (3 * factor + 1) * mass ν i ≤ twoPoint ν (v-y)) :
    twoPoint ν (x-y) * (2 * twoPoint ν (v-u) + mass ν i) ≤ U ν x v y u := by
  have hc : twoPoint ν (x-y) ≤ K^2 * twoPoint ν (x-u) := by
    rw [sq, mul_assoc]
    exact (h.upper y hy).trans
      (mul_le_mul_of_nonneg_left ((div_le_iff₀' hK).mp (h.lower u hu)) hK.le)
  have hv : twoPoint ν (v-u) ≤ factor * mass ν i := by
    apply NearLeg.point_near hν (by positivity)
    rw [dist_eq_norm] at huv
    linarith only [huv, norm_nonneg (v-u)]
  have ha := mass_pos hν i
  have hx := twoPoint_nonneg hν (x-u)
  have hnear := twoPoint_nonneg hν (v-u)
  have hh : twoPoint ν (x-y) * (3 * twoPoint ν (v-u) + mass ν i) ≤
      twoPoint ν (x-u) * twoPoint ν (v-y) := by
    refine (mul_le_mul hc (show 3 * twoPoint ν (v-u) + mass ν i ≤
      (3 * factor + 1) * mass ν i by linarith only [hv]) (by positivity) (by positivity)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hg hx)
  exact le_trans (by linarith only [hh]) (determinant hν x u v y)

private theorem local_error (hν : IsFreeBoundaryState betaChi ν) (hK : 0 < K)
    (h : Frame ρ ν K i j x t L) (hd : d ≤ i) (hy : y ∈ box (4*2^i))
    (hvy : (2:ℝ)^(i-d) ≤ dist v y) :
    U ν y y x v ≤ twoPoint ν (x-y) * (K^3 * ((2:ℝ)^d)^ρ.val * amp ν i) := by
  have hw : NearLeg.width ν ρ.val (i-d) ≤ ((2:ℝ)^d)^ρ.val * (K * amp ν i) := by
    have hs := Long.Range.dyadicWeight_scale (Fusion.B ν) ρ.val (Nat.sub_le i d)
    have he : (2:ℝ)^i / 2^(i-d) = 2^d := by
      rw [div_eq_iff (by positivity), ← pow_add, Nat.add_sub_of_le hd]
    rw [he] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (h.record.width hν) (by positivity))
  have hx := (div_le_iff₀' hK).mp (h.lower y hy)
  have hg := twoPoint_nonneg hν (x-y)
  refine (h.one y hy (i-d) (Nat.sub_le ..) v hvy).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hx hK.le) hw
    (NearLeg.width_pos hν _ _).le (by positivity)).trans_eq (by ring)

theorem panel (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (K : ℝ) (hK : 1 ≤ K) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ᶠ i : ℕ in atTop, ∃ P Q Y, Panel ρ ν K δ D i P Q Y := by
  have hk := zero_lt_one.trans_le hK
  have hf := factor_pos
  obtain ⟨d,hd,hg⟩ := gain_at ρ hν hK
    (show 0 < K^2 * (3 * factor + 1) by positivity)
  obtain ⟨δ,hδ,hw⟩ := boxes d hd
  refine ⟨δ,K^3 * ((2:ℝ)^d)^ρ.val / 2,hδ,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop d] with i hi
  obtain ⟨P,Q,Y,hP,hQ,hY,hs⟩ := hw i hi
  refine ⟨P,Q,Y,hP,hQ,hY,fun u hu v hv => ?_⟩
  obtain ⟨ha,huv,hy⟩ := hs u hu v hv
  refine ⟨ha,?_⟩
  intro j x t L h y hym
  have hu' := Critical.Cut.box_subset (show 5*2^i/2 ≤ 4*2^i by omega) ha.left
  have hy' := Critical.Cut.box_subset (show 2^i ≤ 4*2^i by omega) (ha.near hym)
  obtain ⟨hz,hvy⟩ := hy y hym
  have hb := gain hν hk h hu' hy' huv (hg i hi h.record.inner _ hz)
  have he := local_error hν hk h hi hy' hvy
  simpa only [div_mul_eq_mul_div] using Mark.reverse hν hb he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple
