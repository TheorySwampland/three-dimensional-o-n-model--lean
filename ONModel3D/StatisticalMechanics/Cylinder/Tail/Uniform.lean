module

public import ONModel3D.StatisticalMechanics.Cylinder.Tail.Envelope
public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Uniform
import ONModel3D.StatisticalMechanics.Cylinder.Radial.Control
import Mathlib.Tactic

/-! A single upper cutoff on the field works for every polynomial
accuracy and every fixed positive power of the separation. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail

open MeasureTheory Filter
open High (Torus)
open Displacement (separation)
open Shape (widths width_pos)

variable {N L B a b d : ℕ+} {β h h₀ α K : ℝ} {P q : ℕ}

private theorem volume (hs : Selected.Size B.val L a b d) :
    (L.val:ℝ)^3 ≤ Fintype.card (Torus a b d) := by
  simp only [Torus,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  rw [pow_succ,sq,mul_assoc]
  exact mul_le_mul (Nat.cast_le.mpr hs.la)
    (mul_le_mul (Nat.cast_le.mpr hs.lb) (Nat.cast_le.mpr hs.ld)
      (by positivity) (by positivity)) (by positivity) (by positivity)

private theorem total (hs : Selected.Size B.val L a b d)
    (hh : (L.val:ℝ)^(-(2:ℝ)) ≤ h) : (L.val:ℝ) ≤ h * Fintype.card (Torus a b d) := by
  have hp := width_pos L
  have he : (L.val:ℝ)^(-(2:ℝ)) * (L.val:ℝ)^3 = L.val := by
    rw [Real.rpow_neg hp.le,Real.rpow_two]
    field_simp
  exact he.symm.trans_le (mul_le_mul hh (volume hs) (by positivity)
    ((Real.rpow_pos_of_pos hp _).le.trans hh))

private theorem far {u D : ℝ} (hu : 0 ≤ u) (hK : K ≤ L.val)
    (hq : (P:ℝ)+1 ≤ α*q) (hd : (L.val:ℝ)^α ≤ D) (ha : D^q*u ≤ K) :
    (L.val:ℝ)^P*u ≤ 1 := by
  have hp := width_pos L
  have hh : (L.val:ℝ)^(P+1) ≤ D^q := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_pos_of_pos hp _).le hd q)
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast,Nat.cast_add,Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast L.pos) hq
  have he := (mul_le_mul_of_nonneg_right hh hu).trans (ha.trans hK)
  rw [pow_succ,mul_right_comm] at he
  exact le_of_mul_le_mul_right (he.trans_eq (one_mul _).symm) hp

theorem Band.uniform (ht : Band N β B.val h₀) : Displacement.Uniform N β B h₀ := by
  intro α hα P
  obtain ⟨q,hq⟩ := exists_nat_gt (((P:ℝ)+1)/α)
  rw [div_lt_iff₀ hα,mul_comm _ α] at hq
  obtain ⟨C,K,hC,_,he⟩ := ht q
  filter_upwards [he.filter_mono Shape.widths_le, Skew.width_limit.eventually_ge_atTop K,
    Radial.log_le hC one_pos one_pos] with L he' hK hlog a b d hs h hh hu v hv hv' x y hy
  rw [Real.rpow_one,one_mul] at hlog
  have h₀' := (Real.rpow_pos_of_pos (width_pos L) _).le.trans hh
  let w : Spin N := ⟨v,by rw [Metric.mem_sphere,dist_zero_right,hv]⟩
  have ha := he' a b d hs h h₀' hu (hlog.trans (total hs hh)) w hv' x y
  dsimp only
  rw [mean_eq]
  exact far (kernel_nonneg β h (High.box a b d) w x y) hK hq.le
    (hy.trans (le_max_right ..)) ha

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail
