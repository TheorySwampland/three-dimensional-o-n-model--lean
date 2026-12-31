module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Screen.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Slice.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A pair of fields agreeing on a ball has a common positive
lower window. Use the same outer cutoff and the same inner
window for both fields at every finite stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Screen

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Collision (Window)
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {c Δ s A : ℝ} {x y : Point 2}
    {F G : Point 2 → ℝ} {X : Lp ℝ 2 Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

theorem radius_triangle (x y : Point 2) : radius y ≤ radius (y-x) + radius x := by
  rw [← Slice.norm_eq,← Slice.norm_eq,← Slice.norm_eq]
  let X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x
  let Y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 y
  change ‖Y‖ ≤ ‖Y-X‖ + ‖X‖
  exact (congrArg norm (sub_add_cancel Y X).symm).trans_le (norm_add_le _ _)

theorem radius_diff (x y : Point 2) : |radius y - radius x| ≤ radius (y-x) := by
  rw [← Slice.norm_eq,← Slice.norm_eq,← Slice.norm_eq]
  exact abs_norm_sub_norm_le _ _

def mask (s : ℝ) (x y : Point 2) := smoothTransition (2-radius (y-x)^2/s^2)

theorem mask_smooth (s : ℝ) (x : Point 2) : ContDiff ℝ ∞ (mask s x) :=
  smoothTransition.contDiff.comp (contDiff_const.sub ((Sphere.smooth_radius.comp
    (contDiff_id.sub contDiff_const)).div_const _))

theorem mask_mem (s : ℝ) (x y : Point 2) : mask s x y ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem mask_one (hs : 0 < s) (hy : radius (y-x) ≤ s) : mask s x y = 1 := by
  have hh : radius (y-x)^2 / s^2 ≤ 1 := (div_le_one (sq_pos_of_pos hs)).mpr
    (pow_le_pow_left₀ (show 0 ≤ radius (y-x) from sqrt_nonneg _) hy 2)
  exact smoothTransition.one_of_one_le (by linarith only [hh])

theorem mask_zero (hs : 0 < s) (hy : 2*s ≤ radius (y-x)) : mask s x y = 0 := by
  refine smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ (sq_pos_of_pos hs)).mpr ?_))
  linarith only [pow_le_pow_left₀ (mul_pos two_pos hs).le hy 2,sq_nonneg s]

theorem mask_compact (hs : 0 < s) (x : Point 2) : HasCompactSupport (mask s x) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (2*s))
    (fun y hy => ?_)
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact (Collision.norm_le_radius _).trans (le_of_not_ge fun h => hy (mask_zero hs h))

def exhaust (h : ContDiff ℝ ∞ F) (n : ℕ) : RealTest :=
  ((Ward.Round.round_compact 0 n).mul_left (f := F)).toSchwartzMap
    (h.mul ((Sphere.round 0 n).smooth ⊤))

theorem exhaust_apply (h : ContDiff ℝ ∞ F) (n : ℕ) (x : Point 2) :
    exhaust h n x = F x * smoothTransition ((n:ℝ)+1-radius x^2) := by
  change F x * Sphere.round 0 n x = _
  rw [Sphere.round_apply,Sphere.weight,neg_zero,rpow_zero,one_mul]

theorem exhaust_local (h : ContDiff ℝ ∞ F) (s : ℝ) (x : Point 2) :
    ∀ᶠ n in atTop, ∀ y, radius (y-x) ≤ s → exhaust h n y = F y := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((s+radius x)^2)] with n hn
  intro y hy
  have h₁ := (radius_triangle x y).trans (add_le_add hy le_rfl)
  have h₂ : radius y^2 ≤ (n:ℝ) := (pow_le_pow_left₀ (sqrt_nonneg _) h₁ 2).trans hn
  rw [exhaust_apply,smoothTransition.one_of_one_le (by linarith only [h₂]),mul_one]

theorem exhausts (h : ContDiff ℝ ∞ F) (hf : Upper (3-Δ) A F) :
    Exhausts Δ A (exhaust h) F := by
  refine ⟨fun n => ⟨(Ward.Round.round_compact 0 n).mul_left,fun x => ?_⟩,
    fun n x => ?_,fun x => tendsto_const_nhds.congr' ?_⟩
  · rw [exhaust_apply]
    exact mul_nonneg (hf.nonneg x) (smoothTransition.nonneg _)
  · rw [exhaust_apply]
    exact (mul_le_of_le_one_right (hf.nonneg x) (smoothTransition.le_one _)).trans (hf.le x)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (radius x^2)] with n hn
  rw [exhaust_apply,smoothTransition.one_of_one_le (by linarith only [hn]),mul_one]

theorem series (h : ContDiff ℝ ∞ F) (hf : Upper (3-Δ) A F) :
    Density.Series Δ A F (exhaust h) :=
  ⟨(exhausts h hf).window,(exhausts h hf).le,.of_forall (exhausts h hf).tendsto⟩

theorem exists_bulk (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : ContDiff ℝ ∞ F) (hf : Upper (3-Δ) A F) :
    ∃ X, Density.Bulk hu F X := by
  obtain ⟨X,hX⟩ := (exhausts h hf).exists_limit hu hΔ
  exact ⟨X,A,_,series h hf,hX⟩

theorem price_bound (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hA : 0 ≤ A)
    (h : ContDiff ℝ ∞ F) (hf : Upper (3-Δ) A F) (hx : Density.Bulk hu F X) :
    ‖X‖ ≤ A * √|energy Δ (Sphere.weight (3-Δ))| := by
  have ht : DensityReads hu F X := ⟨A,_,exhausts h hf,hx.limit hΔ (series h hf)⟩
  let G := fun x => A * Sphere.weight (3-Δ) x
  have hb (x) : |G x| ≤ A*Sphere.weight (3-Δ) x :=
    (abs_of_nonneg (mul_nonneg hA (Sphere.weight_pos _ _).le)).le
  have hh := dominated_integrable hΔ (measurable_const.mul (Sphere.smooth_weight _).continuous.measurable) hb
  have he : energy Δ G = A^2 * energy Δ (Sphere.weight (3-Δ)) := by
    rw [energy,energy,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [G]
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [ht.norm_sq hΔ,mul_pow,sq_sqrt (abs_nonneg _)]
  exact (energy_mono (fun x => (abs_of_nonneg (hf.nonneg x)).trans_le (hf.le x)) hh).trans
    (he.trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)))

theorem common {a b : RealTest} (ha : Window a) (hb : Window b) (hs : 0 < s)
    (he : ∀ y, radius (y-x) ≤ 2*s → a y = b y) :
    ∃ q : RealTest, Window q ∧ (∀ y, q y ≤ a y) ∧ (∀ y, q y ≤ b y) ∧
      ∀ y, radius (y-x) ≤ s → q y = a y := by
  let q := (ha.1.mul_right (f' := mask s x)).toSchwartzMap
    ((a.smooth ⊤).mul (mask_smooth s x))
  have hq (y) : q y = a y * mask s x y := rfl
  have h₁ (y) : q y ≤ a y := by
    rw [hq]
    exact mul_le_of_le_one_right (ha.2 _) (mask_mem _ _ _).2
  refine ⟨q,⟨ha.1.mul_right,fun y => mul_nonneg (ha.2 y) (mask_mem _ _ _).1⟩,h₁,fun y => ?_,
    fun y hy => by rw [hq,mask_one hs hy,mul_one]⟩
  rcases le_total (radius (y-x)) (2*s) with h|h
  · exact (h₁ _).trans_eq (he _ h)
  rw [hq,mask_zero hs h,mul_zero]
  exact hb.2 _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Screen
end
