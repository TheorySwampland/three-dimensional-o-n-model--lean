module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Strip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The null-axis strip reads the honest spatial matrix coefficient.
A cubic power bound on the plane vectors yields growth of order six. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter Set Complex
open scoped Topology InnerProductSpace
open UniqueCFT.Diamond.Domain (TubeAxis vertical)
open UniqueCFT.Geometry.Wedge (Translation Point)
open UniqueCFT.Entropy.Pressure (heat)
open Axis.Dilation (Continues along along_apply)
open WallFilter.Cone (split_clock shift_heat branch)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Translation H} {u v : Point} {A B C : TubeAxis H}

theorem ray_real (ha : Continues A (along T u)) (hb : Continues B (along T v))
    (hc : Continues C (along T (u+v))) {r : ℝ} (hr : 0 < r) (x : H) (t : ℝ) :
    rayValue A B x r t = ⟪heat C (r/2) x,T.op (t • (u-v)) (heat C (r/2) x)⟫_ℂ := by
  have hz : 0 ≤ (vertical r).im := by simpa using hr.le
  have hp := half_pos hr
  have he : T.op (t • (u-v)) x = (along T u).U t ((along T v).U (-t) x) := by
    rw [along_apply,along_apply,neg_smul,smul_sub,sub_eq_add_neg,T.add]
    rfl
  rw [rayValue,sub_eq_add_neg,← ofReal_neg,ha.add_real hz,hb.add_real hz]
  change ⟪x,heat A r ((along T u).U t (heat B r ((along T v).U (-t) x)))⟫_ℂ = _
  rw [along_apply,← shift_heat hb hr.le,← (split_clock ha hb hc).split _ hr]
  rw [← along_apply T u,← he,show heat C r = heat C (r/2+r/2) by rw [add_halves],
    (branch hc).add _ hp _ hp,(branch hc).symmetric _ hp,shift_heat hc hp.le]

theorem strip_of_ray (ha : Continues A (along T u)) (hb : Continues B (along T v))
    (hc : Continues C (along T (u+v))) (y : ℝ → H)
    (hy : ∀ r ∈ Ioo (0:ℝ) 1, heat C (r/2) (y ((1-r)/2)) = y (1/2))
    {M : ℝ} (hd : ∀ s > 0, ‖y s‖ ≤ M / s^3) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f {z | |z.im| < 1} ∧
      (∀ z : ℂ, |z.im| < 1 → ‖f z‖ ≤ (4^6*M^2) / (1 - |z.im|)^6) ∧
      ∀ t : ℝ, f t = ⟪y (1/2),T.op (t • (u-v)) (y (1/2))⟫_ℂ := by
  let g (r : ℝ) := rayValue A B (y ((1-r)/2)) r
  have he (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
      g r t = ⟪y (1/2),T.op (t • (u-v)) (y (1/2))⟫_ℂ := by
    unfold g; rw [ray_real ha hb hc hr.1,hy r hr]
  refine ⟨_,strip_glue g (fun r _ => ray_hol _ _ _ _) (fun r hr s hs t =>
    (he r hr t).trans (he s hs t).symm),?_,?_⟩
  · intro z hz
    have hu : |z.im| < (1 + |z.im|)/2 := by linarith
    have hs : 0 < (1 - (1 + |z.im|)/2)/2 := by linarith
    refine (ray_bound A B _ hu).trans ((pow_le_pow_left₀ (norm_nonneg _) (hd _ hs) 2).trans_eq ?_)
    rw [div_pow,← pow_mul,show (1 - (1 + |z.im|)/2)/2 = (1 - |z.im|)/4 by ring,div_pow]
    rw [div_div_eq_mul_div]
    ring
  intro t
  exact he _ (by norm_num) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
