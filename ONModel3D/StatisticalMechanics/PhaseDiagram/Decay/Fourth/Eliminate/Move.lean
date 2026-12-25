module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Weight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Bulge
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Small translations of the inner pair do not change the form for the outer windows of
unit potential and of unit mass. The first is exact, the second follows by dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace Filter
open scoped ContDiff Laplacian Topology

variable {S : Form} {f g p q h k d H : Space → ℝ} {a : Space}

theorem laplace_shift (hp : Smooth p) (a : Space) :
    (Δ fun x => p (x - a)) = fun x => (Δ p) (x - a) := funext fun x => by
  simpa using Propagate.laplace_affine hp.smooth 1 a x

theorem Core.shift {r s : ℝ} (hp : Core r p) (ha : r + ‖a‖ ≤ s) : Core s fun x => p (x - a) :=
  ⟨hp.smooth.shifted a,fun x hx => by
    have h1 := hp.inside _ hx
    have h2 := norm_sub_norm_le x a
    linarith⟩

/-- A translation of the inner pair is a translation of the outer pair. -/
theorem shift_pair (hS : Homogeneous S) (hp : Smooth p) (hq : Smooth q) (hh : Smooth h)
    (hk : Smooth k) (a : Space) : S (Δ fun x => p (x - a)) (Δ fun x => q (x - a)) h k =
      S (Δ p) (Δ q) (fun x => h (x - -a)) (fun x => k (x - -a)) := by
  rw [← move hS (hp.shifted a).laplacian (hq.shifted a).laplacian hh hk (-a),laplace_shift hp,
    laplace_shift hq]
  simp

/-- The Laplacian of an outer function can be added to the outer window. -/
theorem outer_add (hS : Homogeneous S) (ho : Outer S) (hp : Core (1/8) p) (hq : Core (1/8) q)
    (hk : Shell k) (hd : Shell d) : S (Δ p) (Δ q) (k + Δ d) (k + Δ d) = S (Δ p) (Δ q) k k := by
  have h1 {u : Space → ℝ} (hu : Shell u) : S (Δ p) (Δ q) (Δ d) u = 0 :=
    ho _ _ _ _ hp.smooth hq.smooth hd.smooth hu.smooth hp.inside hq.inside hd.outside hu.outside
  have h2 : Shell (Δ d) := ⟨hd.smooth.laplacian,fun x hx => by
    by_contra hn
    refine hx (laplacian_support fun h => hn ?_)
    have h3 : tsupport d ⊆ {x | 1 ≤ ‖x‖} := closure_minimal (fun y hy => hd.outside y hy)
      (isClosed_le continuous_const continuous_norm)
    exact h3 h⟩
  have h3 : S (Δ p) (Δ q) k (Δ d) = 0 := by rw [hS.swap_right]; exact h1 hk
  simp only [map_add,LinearMap.add_apply]
  rw [h1 hk,h1 h2,h3]
  ring

theorem level_move (hS : Homogeneous S) (ho : Outer S) (hp : Core (1/16) p) (hq : Core (1/16) q)
    (ha : ‖a‖ ≤ 1/16) : S (Δ fun x => p (x - a)) (Δ fun x => q (x - a)) levelWave levelWave =
      S (Δ p) (Δ q) levelWave levelWave := by
  have hl : Shell levelWave := level_profile.shell
  let w := inverse (fun u => -step u) (1/2)
  have hs : ∀ u : ℝ, 1/2 ≤ u → -step u = -step (1/2) := fun u hu => by
    rw [step_one hu,step_one le_rfl]
  have hw : Smooth w := by
    refine ⟨inverse_smooth step_smooth.neg (by norm_num) hs,
      HasCompactSupport.intro (isCompact_closedBall (0:Space) 4) fun x hx => ?_⟩
    have hx : 4 < ‖x‖ := by simpa using hx
    have h0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    change inverse _ _ x = 0
    rw [inverse_of_ne h0,step_zero,neg_zero]
    rw [one_div]
    exact inv_anti₀ (by norm_num) hx.le
  have hd : Δ w = levelWave := laplace_inverse step_smooth.neg (by norm_num) hs
  have hc {x : Space} (hx : ‖x‖ ≤ 2) : w x = -step (1/2) :=
    inverse_near (by norm_num) hs (by norm_num; exact hx)
  let v : Space → ℝ := fun x => w (x - -a)
  have hv : Smooth v := hw.shifted _
  have hn : Shell (fun x => v x - w x) := by
    refine ⟨⟨hv.smooth.sub hw.smooth,hv.compact.sub hw.compact⟩,fun x hx => ?_⟩
    by_contra hn
    refine hx (sub_eq_zero.mpr ?_)
    have h1 : ‖x - -a‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_neg]; linarith)
    exact (hc h1).trans (hc (by linarith)).symm
  have he : (fun x => levelWave (x - -a)) = levelWave + Δ (fun x => v x - w x) := by
    have h1 : (Δ fun x => v x - w x) = Δ v - Δ w := funext fun x =>
      ContDiffAt.laplacian_sub (hv.smooth.contDiffAt.of_le (by simp))
        (hw.smooth.contDiffAt.of_le (by simp))
    rw [h1,laplace_shift hw,hd]
    funext x
    simp
  rw [shift_pair hS hp.smooth hq.smooth hl.smooth hl.smooth,he]
  exact outer_add hS ho (hp.mono (by norm_num)) (hq.mono (by norm_num)) hl hn

/-- A window dominated by a multiple of another one in the second pair. -/
theorem pair_small (hS : Homogeneous S) (hf : Window f) (hg : Window g) (hH : Window H)
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (lh : ∀ x, |h x| ≤ ε * H x) (lk : ∀ x, |k x| ≤ c * H x) :
    |S f g h k| ≤ ε * c * (√(S f f H H) * √(S g g H H)) := by
  have hz {u : Space → ℝ} {t : ℝ} (ht : 0 < t) (hu : ∀ x, |u x| ≤ t * H x) (x : Space) :
      |(t⁻¹ • u) x| ≤ H x := by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht]
    exact hu x
  have h1 := hS.abs_le hf hg hH (hz hε lh) (hz hc lk)
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at h1
  rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hε),abs_of_pos (inv_pos.mpr hc),← mul_assoc,
    ← mul_inv,inv_mul_le_iff₀ (by positivity)] at h1
  rwa [mul_comm ε]

theorem mass_annulus {x : Space} (hx : massWave x ≠ 0) : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 4 := by
  have h0 : x ≠ 0 := by
    rintro rfl
    exact hx (by simp [massWave,wave])
  have hp := norm_pos_iff.mpr h0
  have h1 : deriv (deriv fun u => u * step u) ‖x‖⁻¹ ≠ 0 := fun h => hx (by
    rw [massWave,wave,h,zero_mul])
  constructor
  · by_contra hn
    refine h1 (second_zero_of_eventually (c := 1) (d := 0) ?_)
    filter_upwards [Ioi_mem_nhds (show (2:ℝ)⁻¹ < ‖x‖⁻¹ from inv_strictAnti₀ hp (not_le.mp hn))]
      with v hv
    rw [step_one (by rw [one_div]; exact le_of_lt hv)]; ring
  · by_contra hn
    refine h1 (second_zero_of_eventually (c := 0) (d := 0) ?_)
    filter_upwards [Iio_mem_nhds (show ‖x‖⁻¹ < (4:ℝ)⁻¹ from
      inv_strictAnti₀ (by norm_num) (not_le.mp hn))] with v hv
    rw [step_zero (by rw [one_div]; exact le_of_lt hv)]; ring

theorem mass_move (hS : Homogeneous S) (ho : Outer S) (hp : Core (1/16) p) (hq : Core (1/16) q)
    (ha : ‖a‖ ≤ 1/16) : S (Δ fun x => p (x - a)) (Δ fun x => q (x - a)) massWave massWave =
      S (Δ p) (Δ q) massWave massWave := by
  have hm := mass_profile.shell
  have sm : Smooth massWave := hm.smooth
  obtain ⟨φ,A,V,hφ⟩ := exists_bulge (a := 1/8) (c := 1/5) (d := 4/5) (b := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have pφ := hφ.profile (by norm_num) le_rfl
  have hH : Window (wave φ) := pφ.shell.smooth.window
  have h8 {u : Space → ℝ} (hu : Core (1/16) u) : Core (1/8) u := hu.mono (by norm_num)
  obtain ⟨P,pP,hP⟩ := exists_zoom_bound hS ho pφ (h8 hp)
  obtain ⟨Q,pQ,hQ⟩ := exists_zoom_bound hS ho pφ (h8 hq)
  obtain ⟨L,hL⟩ := sm.smooth.lipschitzWith_of_hasCompactSupport sm.compact (by simp)
  obtain ⟨M,pM,hM⟩ := sm.exists_bound
  have low {x : Space} (h1 : 5/4 ≤ ‖x‖) (h2 : ‖x‖ ≤ 5) : 1 ≤ 625 * wave φ x := by
    have := hφ.lower (by norm_num) (by norm_num) (x := x) (by norm_num; linarith)
      (by norm_num; linarith)
    linarith
  set c := 625 * (M + 1) with hc
  have pc : 0 < c := by positivity
  have dom {u : Space → ℝ} {t : ℝ} (ht : 0 ≤ t) (h1 : ∀ x, |u x| ≤ t)
      (h2 : ∀ x, u x ≠ 0 → 5/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 5) (x : Space) : |u x| ≤ 625 * t * wave φ x := by
    by_cases hx : u x = 0
    · rw [hx,abs_zero]; exact mul_nonneg (by positivity) (hφ.nonneg x)
    · have := mul_le_mul_of_nonneg_left (low (h2 x hx).1 (h2 x hx).2) ht
      linarith [h1 x]
  set D := S (Δ fun x => p (x - a)) (Δ fun x => q (x - a)) massWave massWave -
    S (Δ p) (Δ q) massWave massWave with hD
  have key (n : ℕ) : |D| ≤ 2 * (625 * (L * 1 + 1)) * c * (√P * √Q) * (1/2)^n := by
    set b : Space := ((2:ℝ)^n)⁻¹ • a with hb
    have h2n : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have nb : ‖b‖ ≤ 1/16 * (1/2)^n := by
      rw [hb,norm_smul,norm_inv,norm_pow,Real.norm_two,
        show ((1:ℝ)/2)^n = (2^n)⁻¹ by rw [one_div,inv_pow],mul_comm]
      exact mul_le_mul_of_nonneg_right ha (inv_nonneg.mpr (by positivity))
    have hp1 : ((1:ℝ)/2)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hz (u : Space → ℝ) : zoom n (fun x => u (x - a)) = fun x => zoom n u (x - b) := by
      funext x
      simp only [zoom,sub_zero,hb,smul_sub]
      rw [smul_inv_smul₀ (by positivity)]
    have sP : Smooth (zoom n p) := hp.smooth.affine (by positivity) 0
    have sQ : Smooth (zoom n q) := hq.smooth.affine (by positivity) 0
    have h1 := mass_zoom hS ho (hp.shift (a := a) (s := 1/8) (by linarith))
      (hq.shift (a := a) (s := 1/8) (by linarith)) n
    have h2 := mass_zoom hS ho (h8 hp) (h8 hq) n
    rw [hz,hz,shift_pair hS sP sQ sm sm] at h1
    let m : Space → ℝ := fun x => massWave (x - -b)
    have an {x : Space} (hx : m x ≠ 0) : 5/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 5 := by
      obtain ⟨h3,h4⟩ := mass_annulus hx
      have h5 := norm_sub_le x (-b)
      have h6 := norm_sub_norm_le x (-b)
      rw [norm_neg] at h5 h6
      constructor <;> linarith
    have an' {x : Space} (hx : massWave x ≠ 0) : 5/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 5 := by
      obtain ⟨h3,h4⟩ := mass_annulus hx
      constructor <;> linarith
    have e1 : ∀ x, |(m - massWave) x| ≤ 625 * ((L * 1 + 1) * (1/2)^n) * wave φ x := by
      refine dom (t := ((L:ℝ) * 1 + 1) * (1/2)^n) (by positivity) (fun x => ?_) fun x hx => ?_
      · have h3 := hL.dist_le_mul (x - -b) x
        rw [Real.dist_eq,dist_eq_norm,sub_sub_cancel_left,neg_neg] at h3
        refine h3.trans ?_
        have h4 := mul_le_mul_of_nonneg_left nb L.coe_nonneg
        have h5 : 0 ≤ (L:ℝ) * (1/2)^n := by positivity
        have h6 : (0:ℝ) ≤ (1/2)^n := by positivity
        linarith
      · by_cases h3 : m x = 0
        · exact an' fun h4 => hx (by rw [Pi.sub_apply,h3,h4,sub_zero])
        · exact an h3
    have e2 : ∀ x, |m x| ≤ c * wave φ x :=
      dom (by positivity) (fun x => (hM _).trans (by linarith)) fun x hx => an hx
    have e3 : ∀ x, |massWave x| ≤ c * wave φ x :=
      dom (by positivity) (fun x => (hM _).trans (by linarith)) fun x hx => an' hx
    have hε : 0 < 625 * (((L:ℝ) * 1 + 1) * (1/2)^n) := by positivity
    have f1 := pair_small hS sP.laplacian.window sQ.laplacian.window hH hε pc e1 e2
    have f2 := pair_small hS sP.laplacian.window sQ.laplacian.window hH pc hε e3 e1
    have he : D = S (Δ (zoom n p)) (Δ (zoom n q)) (m - massWave) m +
        S (Δ (zoom n p)) (Δ (zoom n q)) massWave (m - massWave) := by
      rw [hD,← h1,← h2]
      simp only [map_sub,LinearMap.sub_apply]
      ring
    have hr : √(S (Δ (zoom n p)) (Δ (zoom n p)) (wave φ) (wave φ)) *
        √(S (Δ (zoom n q)) (Δ (zoom n q)) (wave φ) (wave φ)) ≤ √P * √Q :=
      mul_le_mul (Real.sqrt_le_sqrt (hP n)) (Real.sqrt_le_sqrt (hQ n)) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    rw [he]
    refine (abs_add_le _ _).trans ((add_le_add f1 f2).trans ?_)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hr
      (show 0 ≤ 2 * (625 * (((L:ℝ) * 1 + 1) * (1/2)^n)) * c by positivity)).trans_eq (by ring))
    ring
  have hl : Tendsto (fun n : ℕ => 2 * (625 * ((L:ℝ) * 1 + 1)) * c * (√P * √Q) * (1/2)^n) atTop
      (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 * (625 * ((L:ℝ) * 1 + 1)) * c * (√P * √Q))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' hl key))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
