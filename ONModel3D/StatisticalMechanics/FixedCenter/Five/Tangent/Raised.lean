module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Angular
import Mathlib.Tactic

/-! On the distinguished copy replace the first ordinary angular partition
by the shifted partition after raising the exceptional coordinates. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open Coordinate Angular Amplify Set Real

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D b : ℝ} {d : V → ℝ}

def testLine (u v : E → V) (J t : E → ℝ) (b : ℝ) (d : V → ℝ) (B : Finset V)
    (x p : V → ℝ) : ℝ := ∑ i, G u v J t b d B x i * p i

def raisedError (u v : E → V) (J t : E → ℝ) (b : ℝ) (d : V → ℝ) (B : Finset V)
    (x p : V → ℝ) : ℝ :=
  2 * scale b ^ 2 * ∑ i, visits u v J t (raised B d x) i * p i ^ 2

def exceptional (D : ℝ) (B : Finset V) (p : V → ℝ) : ℝ := D ^ 2 / 2 * ∑ i ∈ B, |p i|

omit [Fintype E] [DecidableEq V] in
theorem decode_mem_Icc (hb : 0 < b) (hd : Split.Box d) (z : V → ℝ) :
    decode b d z ∈ Icc 0 d := interior_subset (decode_mem hb hd.pos z)

omit [Fintype E] [DecidableEq V] in
theorem decode_mem_unit (hb : 0 < b) (hd : Split.Box d) (z : V → ℝ) :
    decode b d z ∈ Icc 0 1 :=
  ⟨(decode_mem_Icc hb hd z).1, (decode_mem_Icc hb hd z).2.trans hd.small⟩

theorem abs_firstSlope_le (h : Network u v J D) (hb : 0 < b) (hd : Split.Box d)
    (z : V → ℝ) (i : V) : |firstSlope u v J b d z i| ≤ D ^ 2 / 2 := by
  have hx := decode_mem_unit hb hd z
  rw [firstSlope_eq u v J hb hd, abs_mul, abs_of_nonneg (slope_nonneg h 0 hx.1 _)]
  exact (mul_le_of_le_one_left (slope_nonneg h 0 hx.1 _) (abs_speed_le hb (hd.pos i) _)).trans
    (slope_le h hx i)

private theorem raised_coordinate (h : Network u v J D) (t : E → ℝ) (hb : 0 < b)
    (hd : Split.Box d) (B : Finset V) (z p : V → ℝ) (i : V) :
    let x := decode b d z
    let y := decode b d (z + p)
    let n := visits u v J t (raised B d x) i
    firstSlope u v J b d z i * p i + G u v J t b d B x i * p i -
      2 * scale b ^ 2 * (n * p i ^ 2) - (if i ∈ B then D ^ 2 / 2 * |p i| else 0) ≤
      n * (log (raised B d y i) - log (raised B d x i)) := by
  dsimp only
  have hv := visits_nonneg h t (raised_mem B (decode_mem_Icc hb hd z)).1 i
  by_cases hi : i ∈ B
  · rw [G, ite_eq_left hi, ite_eq_left hi, raised_of_mem hi, raised_of_mem hi, sub_self,
      mul_zero, zero_mul, add_zero]
    have hm := mul_le_mul_of_nonneg_right (abs_firstSlope_le h hb hd z i) (abs_nonneg (p i))
    rw [← abs_mul] at hm
    have he := mul_nonneg (by positivity : 0 ≤ 2 * scale b ^ 2) (mul_nonneg hv (sq_nonneg (p i)))
    linarith only [(le_abs_self _).trans hm, he]
  have he : visits u v J t (raised B d (decode b d z)) i * logRadiusSlope b (d i) (z i) =
      firstSlope u v J b d z i + G u v J t b d B (decode b d z) i := by
    rw [firstSlope_eq u v J hb hd, visits, logRadiusSlope, raised_of_notMem hi,
      G, ite_eq_right hi, decode_apply, speed]
    have hp := (radius_mem hb (hd.pos i) (z i)).1
    field_simp
    ring
  have ht := mul_le_mul_of_nonneg_left ((log_radius hb (hd.pos i)).tangent (z i) (p i)) hv
  rw [mul_sub, ← mul_assoc, he] at ht
  rw [ite_eq_right hi, sub_zero, raised_of_notMem hi, raised_of_notMem hi, decode_apply,
    decode_apply, Pi.add_apply]
  linarith only [ht]

theorem raised_tangent (h : Network u v J D) (t : E → ℝ) (hb : 0 < b)
    (hd : Split.Box d) (B : Finset V) (z p : V → ℝ) :
    let x := decode b d z
    let y := decode b d (z + p)
    (∑ i, firstSlope u v J b d z i * p i) + testLine u v J t b d B x p -
      raisedError u v J t b d B x p - exceptional D B p ≤
      F u v J t (raised B d y) - F u v J t (raised B d x) := by
  dsimp only
  have hx := decode_mem_Icc hb hd z
  have hy := decode_mem_Icc hb hd (z + p)
  have hp (i : V) : 0 < raised B d (decode b d (z + p)) i :=
    (radius_mem hb (hd.pos i) _).1.trans_le (le_raised B hy.2 i)
  have ht := Angular.tangent h t (raised_mem B hx).1 (raised_mem B hy).1
    (fun i hi => ((hp i).ne' hi).elim)
  refine le_trans ?_ (le_sub_iff_add_le'.mpr ht)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => raised_coordinate h t hb hd B z p i
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, testLine,
    raisedError, exceptional] using hs

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
