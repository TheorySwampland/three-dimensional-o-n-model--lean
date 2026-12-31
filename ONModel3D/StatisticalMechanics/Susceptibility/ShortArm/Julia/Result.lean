module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia.Stable
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pick.Result
import Mathlib.Tactic

/-! The two-point Julia inequality for hyperbolic approximants.
Adding the same small future vector to both directions preserves the
two endpoints exactly, even for degenerate directions in the closed cone. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia

open Filter MvPolynomial LeeYang
open scoped Topology

variable {I : Type*} [Fintype I] {N : ℕ+} {a : Fin N} {d : ℕ}
    {P : MvPolynomial (Axis I N) ℝ} {x y u v w : Axis I N → ℝ}

theorem interior (hh : P.IsHomogeneous d) (hp : ∀ e ∈ future I a, P.HyperbolicAt e)
    (hu : u ∈ future I a) (hv : v ∈ future I a) (hw : w ∈ causal I a)
    (he : y = x + u - v) (hx : eval x P ≠ 0) (hy : eval y P ≠ 0) :
    (eval y (dir w P) / eval y P - eval x (dir w P) / eval x P)^2 ≤
      curvature P x w (u+v) * curvature P y w (u+v) := by
  have h₀ := ratio_value (start x u v) P w
  have h₁ := ratio_value (finish he) P w
  have h := Pick.julia (holomorphic hh hp x w hu hv) (upper hh hp x hu hv hw)
    (ratio_deriv (start x u v) (.inl rfl) hx w) (ratio_deriv (finish he) (.inr rfl) hy w)
    (by rw [h₀]; simp) (by rw [h₁]; simp)
  rw [h₁, h₀, neg_sub_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm, sq_abs, Complex.ofReal_re, Complex.ofReal_re] at h
  exact h

theorem continuous_curvature (P : MvPolynomial (Axis I N) ℝ) (x w : Axis I N → ℝ) :
    Continuous (curvature P x w) := by
  have h (Q : MvPolynomial (Axis I N) ℝ) : Continuous fun e => eval x (dir e Q) := by
    simp only [dir, map_sum, map_mul, eval_C]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  exact (continuous_const.mul ((h P).div_const _)).sub ((h (dir w P)).div_const _)

theorem compare (hh : P.IsHomogeneous d) (hp : ∀ e ∈ future I a, P.HyperbolicAt e)
    (hu : u ∈ causal I a) (hv : v ∈ causal I a) (hw : w ∈ causal I a)
    (he : y = x + u - v) (hx : eval x P ≠ 0) (hy : eval y P ≠ 0) :
    (eval y (dir w P) / eval y P - eval x (dir w P) / eval x P)^2 ≤
      curvature P x w (u+v) * curvature P y w (u+v) := by
  let b := beam (fun _ : I => 1) a
  have hb : b ∈ future I a := future_beam a fun _ => one_pos
  let e (t : ℝ) := (u + t • b) + (v + t • b)
  have ht : Tendsto e (𝓝[>] 0) (𝓝 (u+v)) := by
    have hc : Continuous e := by unfold e; fun_prop
    simpa only [e, zero_smul, add_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  refine ge_of_tendsto ((((continuous_curvature P x w).tendsto _).comp ht).mul
    (((continuous_curvature P y w).tendsto _).comp ht)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htb := future_smul hb (show 0 < t from ht)
  exact interior hh hp (causal_add_future hu htb) (causal_add_future hv htb) hw
    (by rw [he]; abel) hx hy

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia
