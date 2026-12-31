module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Triple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the entire weak divergence remainder of the axial
identity at the inner wall. The large cutoff loses only four
powers of its radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open QFTInfra.LatticeMaximalCorrelation (shift)
open NonGaussian Real MeasureTheory Stress.Fixed

variable {F : Frame} {u L D J P e : ℝ} {w z : Site}

theorem traceWeight_velocity (hL : 0 < L) (u : ℝ) (w z : Site) (j : Fin 3) :
    |F.traceWeight L u w z * F.position z j| ≤ (exp F.t ^ 3)⁻¹ * (4*L) := by
  obtain ⟨ha,hb⟩ := cut_mem u (F.position z)
  obtain ⟨hc,hd⟩ := cut_mem u (F.position z - F.position w)
  have h := (F.clip_cut hL).bound z
  rw [traceWeight,abs_mul,abs_mul,abs_of_nonneg h.1]
  rcases le_or_gt (4*L) ‖F.position z‖ with h₀|h₀
  · rw [clip,cut_zero hL h₀,zero_mul,zero_mul,zero_mul]
    positivity
  have hj : |F.position z j| ≤ ‖F.position z‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F.position z) j
  refine mul_le_mul ?_ (hj.trans h₀.le) (abs_nonneg _) (by positivity)
  exact (mul_le_of_le_one_right h.1 (abs_le.mpr
    ⟨by linarith only [hb,hd],by linarith only [ha,hc]⟩)).trans h.2

theorem extent_volume (hL : 1 ≤ L*exp F.t) :
    ((box (F.extent L)).card:ℝ) * (exp F.t ^ 3)⁻¹ ≤ 27 * 9^3 * L^3 := by
  have h₀ : 0 < L := pos_of_mul_pos_left (zero_lt_one.trans_le hL) (exp_pos _).le
  have hp : 0 < F.extent L := Nat.ceil_pos.mpr (by positivity)
  have hh : (F.extent L:ℝ) ≤ 9*(L*exp F.t) := by
    unfold extent
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 8*(L*exp F.t) by positivity),hL]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact (Gap.Screen.Flow.card_le hp).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 3) (by norm_num : (0:ℝ) ≤ 27)).trans_eq (by ring))

theorem traceBulk_bound (E : Count.Estimate F.ν) (hD : 0 < D)
    (hc : Gap.Compact.ProductControl F.ν D)
    (p : Count.Prepared (exp F.t) u P e F.A F.defect)
    (h : F.Reference w (Count.inner (exp F.t) u) J)
    (hw : 8*u ≤ ‖F.position w‖) (hL : 1 ≤ L*exp F.t) (hJ : 0 ≤ J) :
    |F.traceBulk L u w| ≤ 12 * (27 * 9^3) * D^3 * E.B^2 * J * e * L^4 := by
  have h₀ : 0 < L := pos_of_mul_pos_left (zero_lt_one.trans_le hL) (exp_pos _).le
  have he := (Rigid.Special.WallFilter.m_nonneg ..).trans p.error
  have hB := E.positive
  let K := D^3 * E.B^2 * J * e
  have hK : 0 ≤ K := by unfold K; positivity
  have h₁ (j : Fin 3) (z : Site) :
      |F.traceWeight L u w z * (F.position z j * F.traceRatio w (shift z (F.defect j)))| ≤
        (exp F.t ^ 3)⁻¹ * (4*L) * K := by
    by_cases hz : F.traceWeight L u w z = 0
    · rw [hz,zero_mul,abs_zero]
      positivity
    have ha := traceWeight_apart p.radius.1 p.room hw hz
    have hm := (Rigid.Special.WallFilter.prediction_le_m _ F.defect j).trans p.error
    have ht := h.triple E hc hD ha.1 ha.2 (p.vector j).bounded (p.inner_vector j) hm
    rw [← mul_assoc,abs_mul]
    exact mul_le_mul (traceWeight_velocity h₀ u w z j) ht (abs_nonneg _) (by positivity)
  rw [traceBulk]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun j _ =>
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum
      (fun z (_ : z ∈ box (F.extent L)) => h₁ j z)))).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_ofNat]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (extent_volume hL)
    (show 0 ≤ 12*L*K by positivity)).trans_eq (by unfold K; ring))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
