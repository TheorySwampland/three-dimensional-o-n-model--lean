module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response.Limit
import ONModel3D.StatisticalMechanics.LeeYang.Pair
import Mathlib.Tactic

/-! Rayleigh's inequality at both real evaluation points, including the
one corresponding to a complex spin weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response

open MeasureTheory MvPolynomial Filter LeeYang
open scoped Topology

variable {I : Type*} [Fintype I] {N : ℕ+} {a : Fin N}
    {x u v w e z : Axis I N → ℝ} {P : ℕ → MvPolynomial (Axis I N) ℝ}
    {H : (I → Spin N) → ℝ} {M r : ℝ}

private theorem polynomial_nonneg {Q : MvPolynomial (Axis I N) ℝ} {d : ℕ}
    (hh : Q.IsHomogeneous d) (hp : ∀ e ∈ future I a, Q.HyperbolicAt e)
    (hu : u ∈ causal I a) (hv : v ∈ causal I a) (hw : w ∈ causal I a)
    (hx : eval x Q ≠ 0) : 0 ≤ Julia.curvature Q x w (u+v) := by
  have h : eval x (dir (u+v) (dir w Q)) * eval x Q ≤
      eval x (dir w Q) * eval x (dir (u+v) Q) := by
    refine rayleigh_limit (e := beam (fun _ => 1) a) hh ?_ hx
    intro δ hδ s t hs ht
    have hδe := future_smul (future_beam (I := I) (f := fun _ => 1) a
      (fun _ => zero_lt_one)) hδ
    rw [add_assoc u v]
    exact hp _ (future_add (future_smul (causal_add_future hw hδe) hs)
      (future_smul (causal_add_future hu (causal_add_future hv hδe)) ht))
  rw [Julia.curvature, sub_nonneg, div_mul_div_comm, ← sq]
  refine (le_div_iff₀ (sq_pos_of_ne_zero hx)).mpr ?_
  rw [sq,← mul_assoc,div_mul_cancel₀ _ hx]
  exact h

theorem Endpoint.nonnegative {f : (I → Spin N) → ℂ}
    (he : Endpoint P x w (u+v) a H f) (hp : Stable a P)
    (hu : u ∈ causal I a) (hv : v ∈ causal I a) (hw : w ∈ causal I a) :
    0 ≤ (curve H f (signal a w) (signal a (u+v))).re := by
  refine ge_of_tendsto he.hessian ?_
  filter_upwards [he.nonzero,eventually_gt_atTop 0] with n hn hn'
  exact polynomial_nonneg (hp n hn').1 (hp n hn').2 hu hv hw hn

theorem curve_nonneg (had : Admits a H) (hu : u ∈ causal I a)
    (hv : v ∈ causal I a) (hw : w ∈ causal I a) (hZ : Z H (signal a (u-v)) ≠ 0) :
    0 ≤ (curve H (signal a (u-v)) (signal a w) (signal a (u+v))).re := by
  obtain ⟨_,x,P,B,r,_,hp,hr⟩ := had
  have he := endpoint hr hw.1 (e := u+v) (by simp [hu.1,hv.1])
    (z := u-v) (by simp [hu.1,hv.1]) hZ
  exact he.nonnegative hp hu hv hw

theorem curve_zero_nonneg (had : Admits a H) (hu : u ∈ causal I a)
    (hv : v ∈ causal I a) (hw : w ∈ causal I a) :
    0 ≤ (curve H 0 (signal a w) (signal a (u+v))).re := by
  obtain ⟨hH,x,P,B,r,_,hp,hr⟩ := had
  have he := endpoint_zero hr hH hw.1 (e := u+v) (by simp [hu.1,hv.1])
  exact he.nonnegative hp hu hv hw

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response
end
