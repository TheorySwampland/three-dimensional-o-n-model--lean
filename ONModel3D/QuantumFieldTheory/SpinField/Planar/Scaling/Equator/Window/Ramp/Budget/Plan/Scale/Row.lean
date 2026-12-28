module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Ready
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! White rows interacting with each wall, the surviving old magnetic
readings and the new trial. The single-site comparison uses the exact
axial monotonicity, including at rounded radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale
open NonGaussian (boxSum)
open NonGaussian.Threshold (axial axial_nonneg axial_antitone axial_pos boxSum_pos)

variable {ν : State} {R : ℕ} {N U B u : ℝ} {t : Grid ν R N} {i : ℕ}
    {W : Finset Site} {ω : t.Ω W} {z : t.Stops W} {b : ↥(t.B W)}

theorem Prepared.white_bound (p : t.Prepared U B) (hi : i < t.f)
    (hz : u ≤ U * whitePrice ν t.α R t.r) {l : ℕ} (hl : t.reopen i ≤ l) :
    u * (t.extent i : ℝ)^3 * axial ν l ≤ N^(-separation t.α) := by
  have hν := t.resolution.growth.free
  have hw := density_pos hν t.α t.resolution.inner t.outer
  have h := t.resolution.level t.stop hi
  have hd := (h.discounted t.stop (Past.height_mono t hi.le) t.ratio
    (by norm_num) p.room).1
  have hr : (t.extent i : ℝ) ≤ t.r * N^(t.height i + step t.J) := by
    rw [extent,Past.height_succ t]
    exact (radius_bound t.resolution.inner t.size.one
      (add_nonneg (Past.height_nonneg t i) t.resolution.width.le)).2
  have hu := p.nonneg
  have hn := t.size.base
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hd hu).trans (p.wall.trans
    (Real.rpow_le_rpow_of_exponent_le t.size.one ?_)))
  · exact (mul_le_mul (mul_le_mul hz (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 3)
      (by positivity) (by positivity)) (axial_antitone hν hl) (axial_nonneg hν l)
      (by positivity)).trans_eq (by unfold whiteCost Grid.reopen height; ring)
  · unfold separation
    linarith only [margin_pos t.stop.pos]

theorem Prepared.white_wall (p : t.Prepared U B) (hi : i < t.f)
    (hz : u ≤ U * whitePrice ν t.α R t.r) :
    u * (t.extent i : ℝ)^3 * axial ν (t.reopen i) ≤ N^(-separation t.α) :=
  p.white_bound hi hz le_rfl

theorem Prepared.white_extent (p : t.Prepared U B) (hi : i < t.f)
    (hz : u ≤ U * whitePrice ν t.α R t.r) :
    u * (t.extent i : ℝ)^3 * axial ν (t.extent i) ≤ N^(-separation t.α) :=
  p.white_bound hi hz ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 1024)).trans
    ((t.reopen_outer i).trans (t.outer_extent i)))

theorem Prepared.old_extent (p : t.Prepared U B) (hi : i < t.f) (hz : z ∈ t.good ω i)
    (hb : b ∈ t.selected ω ∩ t.alive i z) :
    (∑ j ∈ t.past ω z i b, (t.strength (z j).val)^2 * axial ν (t.extent i)) ≤ 1 := by
  have hν := t.resolution.growth.free
  have hd : max 1 (radius t.r N (t.height i - t.σ)) ≤ t.extent i := by
    refine max_le (radius_pos t.resolution.inner t.size.one (Past.height_nonneg t (i+1)))
      (radius_mono t.r t.size.one ((sub_le_self _ t.resolution.reserve.le).trans
        (Past.height_mono t (Nat.le_succ i))))
  have ha : 0 ≤ t.pairFee ω z i b :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ ((le_add_of_nonneg_right ha).trans
    ((p.past ω i hi z hz b hb).trans ?_))
  · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (axial_antitone hν hd) (sq_nonneg _)
  · apply Real.rpow_le_one_of_one_le_of_nonpos t.size.one
    have hm := margin_pos t.stop.pos
    unfold separation
    linarith only [hm]

theorem trial_extent (t : Grid ν R N) (i : ℕ) :
    t.strength i ^ 2 * axial ν (t.extent i) ≤ 1 := by
  have hν := t.resolution.growth.free
  have hd : radius t.r N (t.height i + t.σ) ≤ t.extent i := by
    rw [extent,Past.height_succ t]
    apply radius_mono t.r t.size.one
    unfold σ
    linarith only [t.resolution.reserve,t.resolution.narrow]
  rw [← le_div_iff₀ (axial_pos hν _)]
  exact (Past.strength_sq t i).trans
    (one_div_le_one_div_of_le (axial_pos hν _) (axial_antitone hν hd))

theorem precision_bound (t : Grid ν R N) {r : ℕ} {F : ℝ}
    (hF : boxSum ν R ≤ F * boxSum ν r) :
    precision t.α ν R t.r / boxSum ν r ≤ F * whitePrice ν t.α R t.r := by
  have hν := t.resolution.growth.free
  have hw := precision_pos hν t.α t.resolution.inner t.outer
  have hs := Real.one_le_rpow t.size.one (epsilon_pos t.stop.pos).le
  rw [whitePrice,t.ratio,← mul_div_assoc,div_le_div_iff₀ (boxSum_pos hν _) (boxSum_pos hν _)]
  exact (mul_le_mul (le_mul_of_one_le_left hw.le hs) hF
    (boxSum_pos hν R).le (by positivity)).trans_eq (by ring)

theorem precision_power (t : Grid ν R N) {r p : ℕ} {F L : ℝ}
    (hF : boxSum ν R ≤ F * boxSum ν r)
    (hp : 1 ≤ p) (hq : 1/(p:ℝ) ≤ epsilon t.α) (hl : 0 ≤ L) (hu : L^p ≤ N) :
    L / boxSum ν r ≤ F * whitePrice ν t.α R t.r := by
  have hν := t.resolution.growth.free
  refine le_trans (div_le_div_of_nonneg_right ?_ (boxSum_pos hν _).le)
    (t.precision_bound hF)
  have hn := t.resolution.large.trans_eq t.ratio.symm
  rw [precision_eq hν t.α t.resolution.inner hn,t.ratio]
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le t.size.one
    (hq.trans (le_trans ?_ t.stop.m_bound.1)))
  · rw [one_div]
    exact (Real.le_rpow_inv_iff_of_pos hl t.size.base.le hp').mpr (by simpa only
      [Real.rpow_natCast] using hu)
  · linarith only [epsilon_le t.stop.pos t.stop.small,t.stop.pos]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
