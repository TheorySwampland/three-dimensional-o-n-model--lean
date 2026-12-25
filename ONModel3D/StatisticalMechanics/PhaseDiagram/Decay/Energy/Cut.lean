module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Shift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Moment
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The square times the smooth cutoff at radius `R`: its twofold lattice
Laplacian vanishes well inside the cutoff and is of order `R⁻²` everywhere,
summable/laplacian.md, the estimate before (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Infrared (step)
open Radial (rad lap square cutoff)

/-- The square with the cutoff at radius one. -/
def profile (y : Fin 3 → ℝ) : ℝ := (∑ k, y k^2) * Real.smoothTransition ((4 - ∑ k, y k^2) / 3)

theorem profile_smooth : ContDiff ℝ 4 profile := by
  have hs : ContDiff ℝ 4 fun y : Fin 3 → ℝ => ∑ k, y k^2 := by fun_prop
  exact hs.mul (Real.smoothTransition.contDiff.comp ((contDiff_const.sub hs).div_const 3))

theorem profile_compact : HasCompactSupport profile := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) 2) fun y hy => ?_
  have h1 : 2 < ‖y‖ := by simpa using hy
  have h2 : 4 ≤ ∑ k, y k^2 := by
    by_contra! hc
    refine absurd h1 (not_lt.mpr ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k => ?_))
    have h3 : y k^2 ≤ ∑ k, y k^2 :=
      Finset.single_le_sum (f := fun k => y k^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
  rw [profile,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]

theorem exists_profile : ∃ M, ∀ y, ‖iteratedFDeriv ℝ 4 profile y‖ ≤ M :=
  (profile_smooth.continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
    (profile_compact.iteratedFDeriv 4)

theorem second_second {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : V → ℝ) (y u v : V) :
    (((g y - g (y+v)) + (g y - g (y-v))) - ((g (y+u) - g (y+u+v)) + (g (y+u) - g (y+u-v)))) +
      (((g y - g (y+v)) + (g y - g (y-v))) - ((g (y-u) - g (y-u+v)) + (g (y-u) - g (y-u-v)))) =
      shifts [u,u,v,v] g (y-u-v) := by
  simp only [shifts]
  rw [show y-u-v+u+u+v+v = y+u+v by abel,show y-u-v+u+u+v = y+u by abel,
    show y-u-v+u+u = y+u-v by abel,show y-u-v+u+v+v = y+v by abel,show y-u-v+u+v = y by abel,
    show y-u-v+u = y-v by abel,show y-u-v+v+v = y-u+v by abel,show y-u-v+v = y-u by abel]
  ring

theorem lap_lap (F : Site → ℝ) (x : Site) : lap (lap F) x = ∑ m : Fin 3, ∑ k : Fin 3,
    ((((F x - F (x+step k)) + (F x - F (x-step k))) -
      ((F (x+step m) - F (x+step m+step k)) + (F (x+step m) - F (x+step m-step k)))) +
     (((F x - F (x+step k)) + (F x - F (x-step k))) -
      ((F (x-step m) - F (x-step m+step k)) + (F (x-step m) - F (x-step m-step k))))) := by
  simp only [lap,Finset.sum_add_distrib,Finset.sum_sub_distrib]

/-- The truncated square of the second moment. -/
def cut (R : ℝ) (x : Site) : ℝ := square x * cutoff R x

theorem cut_eq {R : ℝ} (hR : 0 < R) (x : Site) :
    cut R x = R^2 * profile fun k => (x k : ℝ) / R := by
  have h : ∑ k, ((x k : ℝ) / R)^2 = square x / R^2 := by
    simp only [square,div_pow,Finset.sum_div]
  rw [profile,h,cut,cutoff]
  field_simp

/-- The twofold Laplacian is of order `R⁻²`. -/
theorem cut_bound : ∃ M, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∀ x, |lap (lap (cut R)) x| ≤ M / R^2 := by
  obtain ⟨M,hM⟩ := exists_profile
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨9*M,by positivity,fun R hR x => ?_⟩
  let ι (x : Site) : Fin 3 → ℝ := fun k => (x k : ℝ) / R
  let u (k : Fin 3) : Fin 3 → ℝ := Pi.single k (1/R)
  have hu (k : Fin 3) : ‖u k‖ = 1/R := by
    simp only [u,Pi.norm_single,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hR)]
  have hs (x : Site) (k l : Fin 3) : (step k l : ℝ) / R = u k l := by
    by_cases h : l = k
    · subst h; simp [step,u]
    · simp [step,u,h]
  have h1 (x : Site) (k : Fin 3) : ι (x + step k) = ι x + u k := by
    funext l
    simp only [ι,Pi.add_apply,Int.cast_add,add_div,hs x]
  have h2 (x : Site) (k : Fin 3) : ι (x - step k) = ι x - u k := by
    funext l
    simp only [ι,Pi.sub_apply,Int.cast_sub,sub_div,hs x]
  have hc : cut R = fun x => R^2 * profile (ι x) := funext (cut_eq hR)
  have hb (m k : Fin 3) := shifts_bound [u m,u m,u k,u k] profile_smooth hM (ι x - u m - u k)
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,hu] at hb
  rw [lap_lap]
  have he (m k : Fin 3) : ((((cut R x - cut R (x+step k)) + (cut R x - cut R (x-step k))) -
      ((cut R (x+step m) - cut R (x+step m+step k)) + (cut R (x+step m) - cut R (x+step m-step k)))) +
     (((cut R x - cut R (x+step k)) + (cut R x - cut R (x-step k))) -
      ((cut R (x-step m) - cut R (x-step m+step k)) + (cut R (x-step m) - cut R (x-step m-step k))))) =
      R^2 * shifts [u m,u m,u k,u k] profile (ι x - u m - u k) := by
    rw [← second_second]
    simp only [hc,h1,h2]
    ring
  simp only [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hb m k) (abs_nonneg _)))).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,abs_of_pos (pow_pos hR 2)]
  field_simp
  ring

/-- Only sites within two steps contribute to the twofold Laplacian. -/
theorem lap_lap_congr {F H : Site → ℝ} {x : Site}
    (h : ∀ y, rad x ≤ rad y + 2 → rad y ≤ rad x + 2 → F y = H y) :
    lap (lap F) x = lap (lap H) x := by
  rw [lap_lap,lap_lap]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  have h1 (y : Site) (k : Fin 3) := Radial.rad_add_step_le y k
  have h2 (y : Site) (k : Fin 3) := Radial.rad_sub_step_le y k
  have h3 (y : Site) (k : Fin 3) := Radial.rad_le_add_step y k
  have h4 (y : Site) (k : Fin 3) := Radial.rad_le_sub_step y k
  have a1 := h1 x k; have a2 := h2 x k; have a3 := h3 x k; have a4 := h4 x k
  have b1 := h1 x m; have b2 := h2 x m; have b3 := h3 x m; have b4 := h4 x m
  have c1 := h1 (x+step m) k; have c2 := h2 (x+step m) k
  have c3 := h3 (x+step m) k; have c4 := h4 (x+step m) k
  have d1 := h1 (x-step m) k; have d2 := h2 (x-step m) k
  have d3 := h3 (x-step m) k; have d4 := h4 (x-step m) k
  rw [h x (by omega) (by omega),h (x+step k) (by omega) (by omega),h (x-step k) (by omega) (by omega),
    h (x+step m) (by omega) (by omega),h (x-step m) (by omega) (by omega),
    h (x+step m+step k) (by omega) (by omega),h (x+step m-step k) (by omega) (by omega),
    h (x-step m+step k) (by omega) (by omega),h (x-step m-step k) (by omega) (by omega)]

theorem square_flat (x : Site) : lap (lap square) x = 0 := by
  have h (y : Site) : lap square y = -6 := by
    simp only [lap,Radial.square_add_step,Radial.square_sub_step,Fin.sum_univ_three]
    ring
  rw [funext h]
  simp [lap]

theorem cut_inner {R : ℝ} (hR : 0 < R) {x : Site} (hx : 2 * ((rad x : ℝ) + 2) ≤ R) :
    lap (lap (cut R)) x = 0 := by
  rw [← square_flat x]
  refine lap_lap_congr fun y _ hy => ?_
  have h1 : (rad y : ℝ) ≤ rad x + 2 := by exact_mod_cast hy
  have h2 := Radial.square_le y
  rw [cut,Radial.cutoff_one hR (by nlinarith [(Nat.cast_nonneg (rad y) : (0:ℝ) ≤ rad y)]),mul_one]

theorem cut_outer {r : ℕ} {x : Site} (hr : 0 < r) (hx : 2*r < rad x) : cut r x = 0 := by
  have h1 := Radial.sq_rad_le (r := 2*r) hx.le
  push_cast at h1
  rw [cut,Radial.cutoff_zero (by exact_mod_cast hr) (by linarith),mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
