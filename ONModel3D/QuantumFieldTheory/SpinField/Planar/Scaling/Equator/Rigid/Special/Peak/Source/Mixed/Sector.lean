module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Marked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The marked configuration with one distant endpoint is separated
throughout an open cone. Its position on the physical mesh comes
from a plane height and a transverse cell displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Axis.Purity.Insert (Grid)
open Peak.Wall (terminal tendsto_terminal)
open Selection.Threshold (Fiber)
open Insertion (axisSite axisPoint)
open Thermal.Exclusion.Delete.Exterior (radius_limit)

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} (g : Grid hν u t)
    {P : Fiber} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : Point 2} {s : ℝ} {n : ℕ} {z : Config 2 n}

def cone (s : ℝ) (v : Point 2) := axisPoint s + v

theorem cone_height (hv : v 2 = 0) (s : ℝ) : cone s v 2 = 2 * s := by
  simp [cone, axisPoint, hv]

theorem separated {E : Radial.Forecast.Experiment u P H} (hv : v 2 = 0) (hz : E.Clear s z) :
    Function.Injective (marked (cone s v) z) := by
  refine Fin.cons_injective_of_injective ?_ (Fin.cons_injective_of_injective ?_ hz.2.1.1)
  · rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero] at hi
      have h := congrFun hi 2
      rw [cone_height hv, Pi.zero_apply] at h
      linarith only [h, hz.pos]
    | succ i =>
      rw [Fin.cons_succ] at hi
      have he : 10 * (2 * E.b) < ‖z i‖ := hz.2.1.2 i
      rw [hi, norm_zero] at he
      linarith only [he, E.positive]
  · rintro ⟨i, hi⟩
    have h := norm_le_pi_norm (z i) 2
    rw [Real.norm_eq_abs, hi, cone_height hv] at h
    have h' := hz.2.2 i
    rw [hi] at h'
    linarith only [h, h', hz.pos, le_abs_self (2 * s)]

theorem cell_horizontal (hv : v 2 = 0) (i : ℕ) : g.cell i v 2 = 0 := by
  simp [Grid.cell, Collision.cell, hv]

theorem cell_limit (v : Point 2) :
    Tendsto (fun i => Stress.position (mesh (terminal (t i))) (g.cell i v)) u (𝓝 v) :=
  position_mesh g ((g.follows_cell v (mem_univ _)).mono_left g.large)

theorem cone_limit {w : ℕ → Site} (hs : 0 < s)
    (hw : Tendsto (fun i => Stress.position (g.a i) (w i)) u (𝓝 v)) :
    Tendsto (fun i => Stress.position (g.a i)
      (axisSite ⌊s * terminal (t i)⌋₊ + w i)) u (𝓝 (cone s v)) := by
  have hr := (radius_limit (tendsto_terminal.comp g.tends) hs).mul
    (tendsto_nat_floor_div_atTop.comp (tendsto_exp_atTop.comp g.tends))
  rw [mul_one] at hr
  have hq : Tendsto (fun i => (⌊s * terminal (t i)⌋₊ : ℝ) / exp (t i)) u (𝓝 s) := by
    refine hr.congr' ?_
    filter_upwards [(tendsto_terminal.comp g.tends).eventually_gt_atTop 0] with i hi
    exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hi.ne')
  have ha : Tendsto (fun i => Stress.position (g.a i) (axisSite ⌊s * terminal (t i)⌋₊))
      u (𝓝 (axisPoint s)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    by_cases hj : j = 2
    · subst j
      simp only [Stress.position, g.scale, axisSite, axisPoint, Pi.single_eq_same, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast]
      exact (hq.const_mul 2).congr fun i => by rw [div_eq_mul_inv]; ring
    simp [Stress.position, axisSite, axisPoint, Pi.single_eq_of_ne hj]
  refine (ha.add hw).congr fun i => ?_
  funext j
  simp [Stress.position, mul_add]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
