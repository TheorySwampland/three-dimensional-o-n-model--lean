module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Profile.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Background
import Mathlib.Tactic.FieldSimp

/-! Sliding in one row bounds the profile at large distances. At the
opposite end choose two smaller boxes. The history at the original
mark makes the inner mass negligible compared to the mass in the
larger box, to which sliding applies. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Decay.Flat (mesh mesh_val mesh_vanishing)
open Reheat (profile observation distance distance_limit distance_top)
open Return (Schedule Family rowUnit)
open FirstZero.Return (Tail)
open scoped Topology

variable {D α B c : ℝ} {s : Schedule D} {E : Set ℕ} {F : Tail → FieldLaw 2} {U : Tail}

open Collision.Fusion (A)
open Return (rateAt rateAt_limit rowUnit_eq Active)

private theorem large_step (β : Band) (n d : ℕ) :
    (2:ℝ)^d * rateAt β n (n+d) ≤ pointDecayConstant * slidingConstant := by
  have hp := pointDecayConstant_pos
  have hs := Ratio.Mark.density_slide (Active.band β)
    (by positivity : 0 < (2:ℕ)^n) (by positivity : 0 < (2:ℕ)^d)
  rw [mul_comm ((2:ℕ)^d), ← pow_add, Nat.cast_pow, Nat.cast_two] at hs
  have hu : g β (n+d) ≤ pointDecayConstant * A (XY.freeState β) (2^(n+d)) :=
    Record.Axis.regular_upper (free_regular (in_band β.property)) (one_le_pow₀ one_le_two)
  have hw : (2:ℝ)^d * g β (n+d) ≤
      pointDecayConstant * slidingConstant * A (XY.freeState β) (2^n) := by
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2:ℝ)^d)).trans ?_
    rw [mul_left_comm, mul_assoc pointDecayConstant]
    exact mul_le_mul_of_nonneg_left hs hp.le
  have ht := mul_le_mul_of_nonneg_left hw (sq_nonneg (rowUnit β (mesh n)).val)
  rw [mul_left_comm _ (pointDecayConstant * _), rowUnit_eq, mul_one, mul_left_comm] at ht
  exact ht

theorem distant (hF : Family s F) (hα : 0 < α) (hB : 0 < B) (hh : History s E α B)
    (hc : 0 < c) (hd : Axis s E c) (hu : E ∈ U.val) :
    Tendsto (profile (F U)) atTop (𝓝 0) := by
  have hs := shape hF hα hB hh hc hd hu
  obtain ⟨b, u, ht, _, _, hl⟩ := hF.origin U
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d, hd'⟩ := (hpow.eventually_gt_atTop (pointDecayConstant * slidingConstant / ε)).exists
  have hp : 0 < (2:ℝ)^d := by positivity
  have he := rateAt_limit (b := b) (v := fun i => u i + d) ht hl hp
    (Eventually.of_forall fun i => by rw [pow_add,mul_comm])
  have hb := le_of_tendsto' (he.const_mul ((2:ℝ)^d)) fun i => large_step (b i) (u i) d
  filter_upwards [eventually_ge_atTop ((2:ℝ)^d)] with r hr
  rw [Real.dist_eq, sub_zero, abs_of_pos (hs.pos (hp.trans_le hr))]
  exact (hs.anti hp hr).trans_lt ((mul_lt_mul_iff_right₀ hp).mp
    (hb.trans_lt ((div_lt_iff₀ hε).mp hd')))

private theorem half_mass {β : Band} {r R M : ℕ} {x : ℝ}
    (hα : 0 < α) (hB : 0 < B) (hM : 0 < M) (hR : 0 < R) (hr : 1 ≤ r)
    (hh : Charge.Regular (X β) (1+α) B (M*R))
    (he : (r:ℝ) / (↑(M*R:ℕ) : ℝ) ≤ x) (hx : x ≤ (M:ℝ)⁻¹)
    (hk : B*x * (slidingConstant * (M:ℝ)^2) ≤ 1/2) :
    r ≤ R ∧ X β r ≤ X β R / 2 := by
  have hle : r ≤ R := by
    apply (Nat.cast_le (α:=ℝ)).mp
    have h := (div_le_iff₀ (by positivity)).mp (he.trans hx)
    rwa [Nat.cast_mul, inv_mul_cancel_left₀ (by positivity : (M:ℝ) ≠ 0)] at h
  refine ⟨hle, ?_⟩
  have hr' := hle.trans (Nat.le_mul_of_pos_left R hM)
  have hp : ((r:ℝ) / (↑(M*R:ℕ) : ℝ))^(1+α) ≤ x := by
    refine le_trans ?_ he
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (by positivity : 0 < (r:ℝ) / (↑(M*R:ℕ) : ℝ))
      ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr hr'))
      (le_add_of_nonneg_right hα.le : 1 ≤ 1+α)
  have hpos (n) := (Length.positive (in_band β.property) n).le
  have h₁ : X β r ≤ B*x * X β (M*R) :=
    (hh r hr hr').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp hB.le) (hpos _))
  have h₂ : X β (M*R) ≤ slidingConstant * (M:ℝ)^2 * X β R :=
    Ratio.Window.box_multiple (Active.band β) hR hM
  have hx' := le_trans (by positivity : 0 ≤ (r:ℝ) / (↑(M*R:ℕ) : ℝ)) he
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (mul_nonneg hB.le hx')).trans ?_)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hk (hpos R)).trans_eq (by ring)

private theorem small_step (β : Band) {d n : ℕ} {x : ℝ}
    (hα : 0 < α) (hB : 0 < B) (hn : d ≤ n)
    (hh : Charge.Regular (X β) (1+α) B (2^n))
    (hx : 0 < x) (hu : x ≤ ((2:ℝ)^d)⁻¹)
    (hk : B*x * (slidingConstant * ((2:ℝ)^d)^2) ≤ 1/2)
    (hr : 1 ≤ distance (mesh n) x) :
    (2:ℝ)^d / (54*slidingConstant) ≤ observation β (mesh n) (rowUnit β (mesh n)) x := by
  have hpow : (2:ℕ)^n = 2^d * 2^(n-d) := by rw [← pow_add, Nat.add_sub_of_le hn]
  have hr' : (distance (mesh n) x : ℝ) / (↑(2^n:ℕ) : ℝ) ≤ x := by
    rw [div_le_iff₀ (by positivity), Nat.cast_pow, Nat.cast_two, distance, mesh_val, inv_inv]
    exact Nat.floor_le (by positivity)
  rw [hpow] at hh hr'
  have hu' : x ≤ (↑(2^d:ℕ) : ℝ)⁻¹ := by simpa only [Nat.cast_pow,Nat.cast_two] using hu
  have hk' : B*x * (slidingConstant * (↑(2^d:ℕ) : ℝ)^2) ≤ 1/2 := by
    simpa only [Nat.cast_pow,Nat.cast_two] using hk
  obtain ⟨hy, hhalf⟩ := half_mass hα hB (by positivity) (by positivity) hr hh hr' hu' hk'
  have hl : (1/54) * A (XY.freeState β) (2^(n-d)) ≤
      Critical.Drop.axial (XY.freeState β) (distance (mesh n) x) :=
    Record.Axis.regular_shell (free_regular (in_band β.property)) (one_le_pow₀ one_le_two) hy hhalf
  have hs := Ratio.Mark.density_slide (Active.band β)
    (by positivity : 0 < (2:ℕ)^(n-d)) (by positivity : 0 < (2:ℕ)^d)
  rw [← hpow, Nat.cast_pow, Nat.cast_two] at hs
  have ht := mul_le_mul_of_nonneg_left hs (sq_nonneg (rowUnit β (mesh n)).val)
  rw [mul_left_comm, rowUnit_eq, mul_one, mul_left_comm _ slidingConstant] at ht
  have hp := slidingConstant_pos
  rw [div_le_iff₀' (by positivity), observation]
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hl (sq_nonneg (rowUnit β (mesh n)).val))
    (show 0 ≤ 54*slidingConstant by positivity)))
  exact le_of_eq (by ring)

theorem singular (hF : Family s F) (hα : 0 < α) (hB : 0 < B) (hh : History s E α B)
    (_hc : 0 < c) (_hd : Axis s E c) (hu : E ∈ U.val) :
    Tendsto (profile (F U)) (𝓝[>] 0) atTop := by
  have hp := slidingConstant_pos
  obtain ⟨a, ha, he, hl⟩ := hF.realize (U := U) hu
  have ht := s.grows.comp ha
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨d, hd⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).eventually_ge_atTop (b * (54*slidingConstant))).exists
  let K := slidingConstant * ((2:ℝ)^d)^2
  have hK : 0 < K := by unfold K; positivity
  let x := min ((2:ℝ)^d)⁻¹ ((1/2) / (B*K))
  have hx : 0 < x := by unfold x; positivity
  have hk : B*x * K ≤ 1/2 := by
    rw [mul_comm B, mul_assoc]
    exact (le_div_iff₀ (mul_pos hB hK)).mp (min_le_right ..)
  have h₀ : (2:ℝ)^d / (54*slidingConstant) ≤ profile (F U) x := by
    refine ge_of_tendsto (Return.observation_limit (b := s.b ∘ a) ht hl hx) ?_
    filter_upwards [ht.eventually_ge_atTop d, ha.eventually hh, he,
      (distance_top (mesh_vanishing ht) hx).eventually_ge_atTop 1] with i hi hhi hei hr
    exact small_step (s.b (a i)) hα hB hi (hhi hei) hx (min_le_left ..) hk hr
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hx).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))] with r hr hr'
  exact ((le_div_iff₀ (by positivity)).mpr hd).trans
    (h₀.trans ((hF.origin U).antitone hr hr'.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
