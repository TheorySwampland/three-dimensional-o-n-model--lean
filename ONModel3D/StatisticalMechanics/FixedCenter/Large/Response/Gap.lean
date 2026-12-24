module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Selection
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Rotation
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity
import Mathlib.Algebra.QuadraticDiscriminant

/-! The second moments of one spin in a homogeneous field on a finite
quotient, uniform-phase-diagram/ordering/bubble.md, lines 52–80. The gap
dominates the fourth power of the magnetization, and its derivative in the
field is a covariance with the total spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (mean_mono mean_const_mul mean_add mean_sub mean_const sq_mean_le
  covariance_add covariance_scale variance_nonneg)
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total)

section Covariance

variable {I : Type*} [Fintype I] {N : ℕ+} {H A B : (I → Spin N) → ℝ}

theorem covariance_sq_le (hH : Continuous H) (hA : Continuous A) (hB : Continuous B) :
    covariance H A B ^ 2 ≤ covariance H A A * covariance H B B := by
  have hq (t : ℝ) : 0 ≤ covariance H B B * (t * t) + 2 * covariance H A B * t +
      covariance H A A := by
    have h1 : Continuous fun σ => t * B σ := continuous_const.mul hB
    have h2 : Continuous fun σ => A σ + t * B σ := hA.add h1
    have h3 := variance_nonneg hH h2
    rw [covariance_add hH h2 hA h1, covariance_scale, covariance_comm H _ A, covariance_comm H _ B,
      covariance_add hH hA hA h1, covariance_add hH hB hA h1, covariance_scale, covariance_scale,
      covariance_comm H B A] at h3
    linarith
  have := discrim_le_zero hq
  rw [discrim] at this
  linarith

end Covariance

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {β : ℝ} (p : Site →+ T)
  {e a c : Fin N} {h : ℝ}

theorem tilt_eq_energy (β : ℝ) (e : Fin N) (h : ℝ) :
    tilt β p e h = Plane.energy e Prod.fst (target p) (fun _ => β) (fun _ => h) 0 := by
  funext σ
  simp [tilt, Plane.energy, exchange_eq, projection, total, Finset.mul_sum]

theorem level_pow_le (hβ : 0 ≤ β) (hh : 0 ≤ h) (ha : e ≠ a) :
    level β p e h ^ 4 ≤ gap β p e a h := by
  let H := tilt β p e h
  have hH : Continuous H := continuous_tilt β p e h
  let m (σ : T → Spin N) := Plane.magnet e a Prod.fst (target p) (fun _ => β) (fun _ => h) σ 0
  have hX := continuous_spin_coord (0 : T) e
  have hY := continuous_spin_coord (0 : T) a
  have hr : Continuous fun σ : T → Spin N => Plane.radius e a (σ 0) :=
    (Plane.continuous_radius e a).comp (continuous_apply 0)
  have hm : Continuous m := hr.mul (Plane.continuous_bracket
    (F := fun _ x => XY.re (x 0)) ((Plane.continuous_re 0).comp continuous_snd))
  have h1 : mean H m = level β p e h := by
    have := Plane.mean_bracket (u := Prod.fst) (v := target p) (J := fun _ => β) (h := fun _ => h)
      (U := 0) ha (fun _ _ => rfl) continuous_const hX
    rw [← tilt_eq_energy p β e h, mean_level] at this
    rw [← this]
    refine congrArg (mean H) (funext fun σ => ?_)
    simp only [Plane.place_first, m, Plane.magnet]
    exact (Plane.bracket_const_mul _ _).symm
  have h2 : mean H (fun σ => Plane.split e a Prod.fst (target p) (fun _ => β) (fun _ => h) σ 0 0) =
      gap β p e a h := by
    have := Plane.mean_bracket (u := Prod.fst) (v := target p) (J := fun _ => β) (h := fun _ => h)
      (U := 0) ha (fun _ _ => rfl) continuous_const ((hX.pow 2).sub (hY.pow 2))
    rw [← tilt_eq_energy p β e h] at this
    refine Eq.trans (congrArg (mean H) (funext fun σ => ?_)) this
    rw [Plane.split, ← Plane.bracket_const_mul]
    refine congrArg _ (funext fun x => ?_)
    change _ = (Plane.place ha σ x 0).val e ^ 2 - (Plane.place ha σ x 0).val a ^ 2
    rw [Plane.place_first, Plane.place_second, XY.real_mul]
    ring
  have hs : Continuous fun σ : T → Spin N =>
      Plane.split e a Prod.fst (target p) (fun _ => β) (fun _ => h) σ 0 0 :=
    (hr.mul hr).mul (Plane.continuous_bracket
      (F := fun _ x => XY.re (x 0 * x 0)) ((Plane.continuous_re_mul 0 0).comp continuous_snd))
  rw [← h1, ← h2]
  calc
    mean H m ^ 4 = (mean H m ^ 2)^2 := by ring
    _ ≤ (mean H fun σ => m σ ^ 2)^2 := pow_le_pow_left₀ (sq_nonneg _) (sq_mean_le hH hm) 2
    _ ≤ mean H fun σ => (m σ ^ 2)^2 := sq_mean_le hH (hm.pow 2)
    _ ≤ _ := mean_mono hH ((hm.pow 2).pow 2) hs fun σ => by
      rw [← pow_mul]
      exact Plane.magnet_pow_four_le_split (fun _ => hβ) (fun _ => hh) σ 0

theorem mean_swap_transverse (ha : a ≠ e) (hc : c ≠ e) (F : (T → Spin N) → ℝ) :
    mean (tilt β p e h) (fun σ => F (fun i => swapSpin a c (σ i))) = mean (tilt β p e h) F := by
  let S (σ : T → Spin N) : T → Spin N := fun i => swapSpin a c (σ i)
  have hm : MeasurePreserving S (prior T N) (prior T N) :=
    measurePreserving_pi (fun _ : T => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun _ => swapSpin a c) (fun _ => rotateSpin_measurePreserving _)
  have he (σ : T → Spin N) : tilt β p e h (S σ) = tilt β p e h σ := by
    have h1 : torusEnergy p (S σ) = torusEnergy p σ :=
      Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a c)).inner_map_map _ _
    have h2 : total e (S σ) = total e σ := Finset.sum_congr rfl fun t _ => by
      rw [swapSpin_apply, Equiv.swap_apply_of_ne_of_ne ha.symm hc.symm]
    rw [tilt, tilt, action, action, h1, h2]
  have hS : MeasurableEmbedding S :=
    (Homeomorph.piCongrRight fun _ : T => swapSpin a c).measurableEmbedding
  rw [mean, mean]
  congr 1
  refine Eq.trans ?_ (hm.integral_comp hS fun σ => F σ * Real.exp (tilt β p e h σ))
  exact integral_congr_ae (.of_forall fun σ => by simp only [he]; rfl)

/-- All transverse second moments agree. -/
theorem gap_eq (ha : a ≠ e) :
    gap β p e a h = 1 - (N:ℕ) * mean (tilt β p e h) (fun σ => (σ 0).val a ^ 2) := by
  let H := tilt β p e h
  have hH : Continuous H := continuous_tilt β p e h
  have hc (k : Fin N) : Continuous fun σ : T → Spin N => (σ 0).val k ^ 2 :=
    (continuous_spin_coord 0 k).pow 2
  have ht (k : Fin N) (hk : k ≠ e) :
      mean H (fun σ => (σ 0).val k ^ 2) = mean H (fun σ => (σ 0).val a ^ 2) := by
    have := mean_swap_transverse (β := β) (h := h) p ha hk (fun σ => (σ 0).val a ^ 2)
    simpa only [swapSpin_apply, Equiv.swap_apply_left] using this
  have h1 : ∑ k, mean H (fun σ => (σ 0).val k ^ 2) = 1 := by
    rw [← mean_finset_sum β p e h _ hc]
    refine Eq.trans (congrArg (mean H) (funext fun σ => ?_)) (mean_const hH 1)
    have := EuclideanSpace.real_norm_sq_eq (σ 0).val
    rw [norm_eq_of_mem_sphere, one_pow] at this
    exact this.symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
    Finset.sum_congr rfl fun k hk => ht k (Finset.ne_of_mem_erase hk), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub N.pos, Nat.cast_one] at h1
  have h2 : gap β p e a h =
      mean H (fun σ => (σ 0).val e ^ 2) - mean H (fun σ => (σ 0).val a ^ 2) :=
    mean_sub H (hc e) (hc a) hH
  rw [h2]
  linarith

/-- The sum of one transverse coordinate squared. -/
def square (c : Fin N) (σ : T → Spin N) : ℝ := ∑ x, (σ x).val c ^ 2

omit [AddCommGroup T] in
theorem continuous_square (c : Fin N) : Continuous (square (T := T) c) :=
  continuous_finsetSum _ fun x _ => (continuous_spin_coord x c).pow 2

theorem mean_square : mean (tilt β p e h) (square c) =
    Fintype.card T * mean (tilt β p e h) (fun σ => (σ 0).val c ^ 2) := by
  unfold square
  have hc (x : T) : Continuous fun σ : T → Spin N => (σ x).val c ^ 2 :=
    (continuous_spin_coord x c).pow 2
  rw [mean_finset_sum β p e h _ hc]
  have hs (x : T) : mean (tilt β p e h) (fun σ => (σ x).val c ^ 2) =
      mean (tilt β p e h) (fun σ => (σ 0).val c ^ 2) := by
    have := mean_shift β p e h (F := fun σ => (σ 0).val c ^ 2) (hc 0) x
    simpa only [torusShift, add_zero] using this
  simp [hs]

theorem gap_deriv (hc : c ≠ e) (h : ℝ) :
    HasDerivAt (gap β p e c) (-((N:ℕ) / Fintype.card T *
      covariance (tilt β p e h) (square c) (total e))) h := by
  have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : gap β p e c = fun s => 1 - (N:ℕ) / Fintype.card T *
      mean (tilt β p e s) (square c) := by
    funext s
    rw [gap_eq p hc, mean_square]
    field_simp
  rw [h1]
  have := mean_deriv (continuous_action β p) (continuous_square (T := T) c)
    (continuous_total e T) h
  exact (this.const_mul _).const_sub 1

theorem level_deriv (e : Fin N) (h : ℝ) : HasDerivAt (level β p e)
    (covariance (tilt β p e h) (total e) (total e) / Fintype.card T) h := by
  have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : level β p e = fun s => mean (tilt β p e s) (total e) / Fintype.card T := by
    funext s
    rw [mean_total]
    field_simp
  rw [h1]
  exact (mean_deriv (continuous_action β p) (continuous_total e T) (continuous_total e T)
    h).div_const _

theorem level_mono (β : ℝ) (e : Fin N) : Monotone (level β p e) :=
  monotone_of_hasDerivAt_nonneg (fun h => level_deriv p e h) fun h =>
    div_nonneg (variance_nonneg (continuous_tilt β p e h) (continuous_total e T))
      (Nat.cast_nonneg _)

theorem level_le_one (β : ℝ) (e : Fin N) (h : ℝ) : level β p e h ≤ 1 := by
  rw [← mean_level β p e h 0]
  exact LayerBridge.Capacity.mean_le (continuous_tilt β p e h) (continuous_spin_coord 0 e)
    fun σ => (le_abs_self _).trans (abs_coord_le _ e)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
