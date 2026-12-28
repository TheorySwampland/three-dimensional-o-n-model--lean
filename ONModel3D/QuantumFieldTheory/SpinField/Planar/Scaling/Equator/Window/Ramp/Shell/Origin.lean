module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the same rate and grid constants for the free lattice and
the finite shells. The base threshold may be raised after this choice
to handle any fixed bound on the number of rectangles. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open Filter MeasureTheory Finset StatisticalMechanics
open Budget.Plan (Grid Reserve)
open Budget.Plan.Scale
open NonGaussian
open Stress.Fixed.Construction.Displacement.Report

structure Origin (ν : Channel.State) where
  α : ℝ
  C : ℝ
  growth : Growth ν α C
  E : ℝ
  A : ℝ
  γ : ℝ
  calibration : Bridge.Calibration ν E A γ
  D : ℝ
  positive : 0 < D
  cover : Budget.Cover ν D 3
  finiteCover : Budget.FiniteCover D 3
  J : ℕ
  mesh : 0 < step J
  fine : step J ≤ epsilon α
  margin_le : step J ≤ margin α / 16384
  a : Reserve α J
  d : Rate
  cost : D ≤ d.C
  old : Problem.constant D E A γ ≤ d.C
  base : 72 * |betaChi| ≤ d.C
  narrow : 4*d.α ≤ Grid.tolerance α
  depth : 1/(d.p:ℝ) ≤ a.γ
  wide : 26*a.β ≤ d.α
  l : ℕ
  power : Power d l

namespace Origin

variable {ν : Channel.State} {b : ℝ}

theorem choose (hν : IsFreeBoundaryState betaChi ν) (hb : 0 < b) (c : ℝ) (p₀ : ℕ) :
    ∃ o : Origin ν, step o.J ≤ b ∧ c ≤ o.d.C ∧ p₀ ≤ o.d.p := by
  obtain ⟨α,C,h⟩ := growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  obtain ⟨E,A,γ,w⟩ := Bridge.calibrated hν
  obtain ⟨D,hD,hf,hc⟩ := Budget.covers_of_twist Current.bounded_twist
  have ht : 0 < Grid.tolerance α := by
    have hm := margin_pos h.pos
    unfold Grid.tolerance Grid.separation
    positivity
  obtain ⟨J,hj,h₁⟩ := step_exists (lt_min hb (lt_min (epsilon_pos h.pos)
    (div_pos (margin_pos h.pos) (by norm_num : (0:ℝ) < 16384))))
  obtain ⟨hb',h₂⟩ := le_min_iff.mp h₁
  obtain ⟨he,hm⟩ := le_min_iff.mp h₂
  let κ := min 1 (Grid.tolerance α / 4)
  have hk : 0 < κ := lt_min zero_lt_one (by positivity)
  obtain ⟨a,ha⟩ := Budget.Plan.reserve h.pos hj hk
  let B := max (max c D) (max (Problem.constant D E A γ) (72 * |betaChi|))
  obtain ⟨d,hd,hp,hk',hu⟩ := a.rate B p₀ hk (min_le_left ..)
  obtain ⟨l,hl⟩ := power_exists d
  have hw : 4 * d.α ≤ Grid.tolerance α := by
    rw [hk',mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp (min_le_right ..)
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hd
  obtain ⟨hc',hD'⟩ := max_le_iff.mp h₃
  obtain ⟨ho,hb₀⟩ := max_le_iff.mp h₄
  exact ⟨⟨α,C,h,E,A,γ,w,D,hD,hc ν hν,hf,J,hj,he,hm,a,d,hD',ho,hb₀,hw,hu,
    ha.trans_eq hk'.symm,l,hl⟩,hb',hc',hp⟩

variable (o : Origin ν)

theorem transits (k : ℕ) : o.a.transits ν k :=
  Bridge.transit o.growth.free o.a.time
    (by linarith only [o.a.distance,o.a.small]) o.a.transit k

theorem plans (h : o.a.raw o.growth.free o.C o.d) (m : ℕ) :
    ∃ d : Rate, o.d.C ≤ d.C ∧
      ∀ᶠ r : ℕ in atTop, ∀ c : Site, ∀ B : Finset (Site × Site), B.card ≤ m →
        Budget.Plans o.growth.free 3 4 2 d c r (B.biUnion Layer.rect) := by
  obtain ⟨z,hz⟩ := Budget.Plan.lattice Current.bounded_twist o.growth o.a
    o.mesh o.fine o.depth o.wide (o.transits _) h m
  exact ⟨Budget.raise o.d z,le_rfl,Eventually.of_forall hz⟩

theorem ramp (h : o.a.raw o.growth.free o.C o.d) : Layer.Ramp ν := by
  apply o.cover.ramp o.calibration
  intro m
  obtain ⟨d,hd,hp⟩ := o.plans h m
  exact ⟨d,4,2,zero_le_two,o.cost.trans hd,hp⟩

end Origin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
