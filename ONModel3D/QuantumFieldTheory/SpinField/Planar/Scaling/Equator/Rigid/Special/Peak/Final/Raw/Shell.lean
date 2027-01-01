module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Coefficient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Localize the angular integral to an annulus with a smooth
dyadic difference. Its relative derivatives are uniformly bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Source.Gate (Coefficient polynomial polynomial_zero safe safe_eq safe_pos coeff coeff_le
  factor factor_pos)
open Equator.Quiet.Profile.Insertion (cut_one cut_zero cut_smooth)
open scoped ContDiff

namespace Angular

variable {P : Tile} {f g : Point 2 → ℝ} {n : ℕ}

def shell (R : ℝ) (x : Point 2) := cut R x - cut (R/2) x

theorem shell_smooth (R : ℝ) : ContDiff ℝ ∞ (shell R) :=
  (cut_smooth _).sub (cut_smooth _)

theorem shell_location {R : ℝ} (hr : 0 < R) (hx : shell R x ≠ 0) :
    ‖x‖ ∈ Icc (R/10) (10*R) := by
  constructor
  · by_contra! h
    exact hx (by rw [shell,cut_one hr (by linarith only [h,hr]),
      cut_one (half_pos hr) (by linarith only [h,hr]),sub_self])
  by_contra! h
  exact hx (by rw [shell,cut_zero hr (by linarith only [h,hr]),
    cut_zero (half_pos hr) (by linarith only [h,hr]),sub_self])

theorem cut_change {R : ℝ} (hr : 0 < R) (a : ℝ) (y : Point 2) :
    cut (R*a) y = cut a (R⁻¹ • y) := by
  rw [cut,cut,Stress.Geometry.radius_smul (inv_pos.mpr hr).le]
  congr 2
  rw [mul_pow,mul_pow,inv_pow]
  ring

theorem shell_change {R : ℝ} (hr : 0 < R) (y : Point 2) :
    shell R y = shell 1 (R⁻¹ • y) := by
  rw [shell,shell,← cut_change hr,← cut_change hr,mul_one,mul_one_div]

def shellModel (c : Coefficient) (v : Point 2) := shell 1 (c.1 + c.2 • v)

theorem shell_regular : ContDiff ℝ ∞ (Function.uncurry shellModel) := by
  have h : ContDiff ℝ ∞ (fun p : Coefficient × Point 2 => p.1.1 + p.1.2 • p.2) := by fun_prop
  exact (shell_smooth 1).comp h

theorem shell_uniform :
    ∃ C ≥ (1:ℝ), ∀ {P B}, Patch P B → ∀ {R : ℝ}, 0 < R → ‖P.center‖ ≤ 20*R →
      ∀ x : Point 2, ‖x‖ ≤ 1 → Budget (fun v => shell R (P.source v)) x C := by
  obtain ⟨C,hC,h⟩ := uniform shell_regular
  refine ⟨C,hC,?_⟩
  intro P B e R hr hc x hx
  have ha : ‖(R⁻¹ • P.source x, P.side/R)‖ ≤ 100 := by
    rw [Prod.norm_def,max_le_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
      inv_mul_eq_div,Real.norm_of_nonneg (div_pos e.positive hr).le,
      div_le_iff₀ hr,div_le_iff₀ hr]
    exact ⟨by linarith only [e.near hx,hc,hr],by linarith only [e.small,hc,hr]⟩
  refine h _ ha _ _ ((shell_smooth R).comp (source_smooth P)) ?_
  filter_upwards with v
  change shell 1 (R⁻¹ • P.source x + (P.side/R) • v) = shell R (P.source (x+v))
  rw [shell_change hr,Tile.source,Tile.source,smul_add P.side,← add_assoc,
    smul_add R⁻¹ (_+_) (P.side • v),smul_smul,inv_mul_eq_div]

theorem cutoff_uniform :
    ∃ C ≥ (1:ℝ), ∀ x : Point 2, ‖x‖ ≤ 1 → Budget (cut (1/32)) x C := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun x v : Point 2 => cut (1/32) (x+v))) :=
    (cut_smooth _).comp (contDiff_fst.add contDiff_snd)
  obtain ⟨C,hC,hc⟩ := uniform h
  exact ⟨C,hC,fun x hx => hc x (hx.trans (by norm_num)) x _ (cut_smooth _) .rfl⟩

end Angular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
