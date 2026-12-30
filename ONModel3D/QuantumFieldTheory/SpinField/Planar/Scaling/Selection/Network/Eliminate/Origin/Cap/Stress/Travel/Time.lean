module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Travel.Field
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Displacement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The time derivative of every moving stress centre is the value of
the locally constant field there. Magnetic points follow the special flow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Travel

open QFTInfra.Foundation QFTInfra.CFT Filter
open Thermal.Exclusion.Delete.Exterior
open Shell (Slots Valid region velocity)
open Shell.Flow (Ready shear chart)
open Planar.Stress.Multiple.Expansion.Window (Block)
open scoped Topology ContDiff

variable {R ρ t Δ : ℝ} {u : Slots} {b : Block} {n : ℕ} {y : Point 2}

open Planar.Stress.WardFlux
open Shell.Flow (clock scale radius_move)

private theorem move_deriv {x : Point 2} {s : ℝ} {j : Fin 3} (h : 0 < Chart.den j s x) :
    HasDerivAt (fun r => Chart.move j r x) (specialField (Chart.move j s x) j) s := by
  have hid := hasDerivAt_id' s
  have hd : HasDerivAt (fun r => Chart.den j r x) (-(2 * x j) + 2*s*radius x^2) s := by
    refine ((((hid.const_mul 2).mul_const (x j)).const_sub 1).add
      ((hid.pow 2).mul_const (radius x^2))).congr_deriv ?_
    norm_num
  have hn := ((hid.mul_const (radius x^2)).smul_const (axis (d := 2) j)).const_sub x
  refine ((hd.inv h.ne').smul hn).congr_deriv ?_
  rw [specialField, radius_move h]
  funext k
  simp only [Pi.inv_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
    smul_eq_mul, Chart.move, show axis (d := 2) j j = 1 by simp [axis]]
  field_simp
  unfold Chart.den
  ring

private theorem chart_smooth {x : Point 2} (hr : Ready ρ t) (hx : x ∈ region (Point 2)) :
    ContDiffAt ℝ ∞ (fun r => chart ρ r x) t := by
  have hn : Chart.den 2 (clock ρ t x) x ≠ 0 := (hr.scale_pos hx).ne'
  have hd : ContDiff ℝ ∞ (fun r => Chart.den 2 (clock ρ r x) x) := by
    unfold Chart.den clock
    fun_prop
  exact (hd.contDiffAt.inv hn).smul
    (show ContDiffAt ℝ ∞ (fun r => x - (clock ρ r x * radius x ^ 2) • axis 2) t by
      unfold clock
      fun_prop)

theorem centre_smooth (_hR : 0 < R) (hr : Ready ρ t) (hu : Valid u) (i : Fin u.length) :
    ContDiffAt ℝ ∞ (fun r => Window.centre R u ρ r i) t :=
  (chart_smooth hr (hu.2 _ (Window.point_mem u i))).const_smul R

private theorem centre_deriv (hR : 0 < R) (hr : Ready ρ t) (hu : Valid u) (i : Fin u.length) :
    HasDerivAt (fun r => Window.centre R u ρ r i)
      (field R u ρ t (Window.centre R u ρ t i)) t := by
  let x := Window.point u i
  have h : 0 < Chart.den 2 (clock ρ t x) x := hr.scale_pos (hu.2 _ (Window.point_mem u i))
  have hc : HasDerivAt (fun r => clock ρ r x) (ρ⁻¹ * Shell.base x) t := by
    simpa only [one_mul, clock] using! ((hasDerivAt_id' t).mul_const ρ⁻¹).mul_const (Shell.base x)
  have hd := (move_deriv h).scomp t hc
  refine (hd.const_smul R).congr_deriv ?_
  rw [(field_site hR hr hu i).self_of_nhds, mul_comm ρ⁻¹, mul_smul]
  rfl

theorem trajectory (hR : 0 < R) (hρ : 8192 < ρ) (hr : Ready ρ t) (hu : Valid u)
    {x : Config 2 n} (hx : ∀ k, x k 0 ≠ 0)
    (hy : Free₀ (128*R) (Cap.transport (ρ*R) t ∘ x)) :
    HasDerivAt (fun r => Window.config R u ρ r (Cap.transport (ρ*R) r ∘ x))
      (field R u ρ t ∘ Window.config R u ρ t (Cap.transport (ρ*R) t ∘ x)) t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    simp only [Window.config, Fin.append_left, Function.comp_apply]
    exact centre_deriv hR hr hu i
  | right i =>
    simp only [Window.config, Fin.append_right, Function.comp_apply]
    have hs : 0 < ρ*R := mul_pos (by linarith only [hρ]) hR
    have hh : 10*(128*R) < ‖Cap.transport (ρ*R) t (x i)‖ := hy.2 i
    rw [field_outer hR hr hu _ (by linarith only [hh,hR])]
    exact Window.transport_deriv hs (hx i) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Travel
end
