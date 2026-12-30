module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Vacuum
import Mathlib.Tactic.Positivity

/-! Positions of the lattice pairs used for calibration converge
to the physical separation in the initial chart. This identifies
the bare coefficient at an actual off-diagonal insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Stress.Fixed Peak Peak.Wall Peak.Curvature
open Stress.Fixed.Construction.Mesh
open StatisticalMechanics
open Equator.Quiet.Profile.Primitive (Family Control)
open Equator.Quiet.Profile.Count (dilation)
open Thermal.Exclusion.Delete.Exterior (radius_limit)

def axisSite (k : ℕ) : Site := Pi.single 2 (2 * (k : ℤ))

def axisPoint (t : ℝ) : Point 2 := Pi.single 2 (2 * t)

theorem axis_radius {t : ℝ} (ht : 0 < t) : radius (axisPoint t) = 2 * t := by
  simp [QFTInfra.Foundation.radius, axisPoint, Pi.single_apply,
    Real.sqrt_sq (show 0 ≤ 2 * t by positivity)]

theorem position_axis {l : Filter ℕ} {G : ℕ → Frame} {q : ℕ → ℕ} {t : ℝ}
    (ht : Tendsto (fun n => (G n).t) l atTop)
    (hq : Tendsto (fun n => (q n : ℝ) / terminal (G n).t) l (𝓝 t)) :
    Tendsto (fun n => (G n).position (axisSite (q n))) l (𝓝 (axisPoint t)) := by
  have hw := tendsto_nat_floor_div_atTop.comp (tendsto_exp_atTop.comp ht)
  have hr : Tendsto (fun n => (q n : ℝ) / exp (G n).t) l (𝓝 t) := by
    have hu := hq.mul hw
    rw [mul_one] at hu
    refine hu.congr' ?_
    filter_upwards [(tendsto_terminal.comp ht).eventually_gt_atTop 0] with n hn
    change (q n : ℝ) / terminal (G n).t * (terminal (G n).t / exp (G n).t) = _
    exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  refine tendsto_pi_nhds.mpr fun j => ?_
  by_cases hj : j = 2
  · subst j
    simpa only [Frame.position, dilation, axisSite, axisPoint, Pi.single_eq_same,
      Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, mul_div_assoc] using hr.const_mul 2
  · simp only [Frame.position, dilation, axisSite, axisPoint, Pi.single_eq_of_ne hj,
      Int.cast_zero, zero_div, tendsto_const_nhds]

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ U t : ℝ} {E : Correction Y F O m b t₀} {x : ℕ → Sample}
    {ν : Grid.Law} {V : ℝ → Fin 3 → Observable} {A : ℝ → ℝ → ℝ → Observable}
    {g : Control} {l : Ultrafilter ℕ} {G : ℕ → Frame}

theorem axial_vacuum
    (h : Family g ν Y O' V b t₀ E.β τ A) (hO : O ⊆ O')
    (hx : ∀ n, Sample.Valid E (x n)) (hd : Tendsto (Sample.depth ∘ x) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ x) atTop (𝓝 0)) (hl : (l : Filter ℕ) ≤ atTop)
    (hU : AxialLaw l ν (fun n => terminal (x n).j) (stepReading E x (atVisit A x)) U)
    (hν : ∀ n, (G n).ν = ν) (hA : ∀ n, (G n).A = atVisit A x n)
    (hj : ∀ n, (G n).t = (x n).j) (ht : 0 < t) :
    ∃ z : ℕ → Site, Tendsto (fun n => (G n).position (z n)) l (𝓝 (axisPoint t)) ∧
      ∀ (u v : ℕ → ℝ) (ω : ℕ → Point 2 → ℝ),
      Tendsto (fun n => (G n).pair (u n) (v n) (z n) 0 (ω n) / Sample.size E (x n) ^ 2)
        l (𝓝 (vacuum U (axisPoint t))) := by
  have ht' : Tendsto (fun n => ((x n).j : ℝ)) l atTop :=
    (tendsto_atTop_mono (fun n => (hx n).depth_le) hd).mono_left hl
  have hr := radius_limit (tendsto_terminal.comp ht') ht
  refine ⟨fun n => axisSite ⌊t * terminal (x n).j⌋₊, position_axis ?_ ?_, fun u v ω => ?_⟩
  · simpa only [hj] using ht'
  · simpa only [hj, Function.comp_apply] using hr
  · rw [vacuum, axis_radius ht]
    exact axial_limit h hO hx hd hv hl hU hν hA u v ω ht hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
