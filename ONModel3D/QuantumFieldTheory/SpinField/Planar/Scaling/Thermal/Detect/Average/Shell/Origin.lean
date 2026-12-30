module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Bridge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Choose the same rate and grid constants for the free lattice and
the finite shells, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell

section

variable {β : ℝ} {T : ℕ}

open Filter MeasureTheory Finset StatisticalMechanics
open Budget.Plan.Scale
open NonGaussian
open Stress.Fixed.Construction.Displacement.Report

structure Origin where
  α : ℝ
  C : ℝ
  growth : Budget.Plan.UniformGrowth α C
  E : ℝ
  A : ℝ
  γ : ℝ
  calibration : Bridge.Calibrated E A γ
  D : ℝ
  positive : 0 < D
  finiteCover : ∀ (β : ℝ) [Coupling β], Budget.FiniteCover β D 3
  J : ℕ
  mesh : 0 < step J
  fine : step J ≤ epsilon α
  margin_le : step J ≤ margin α / 16384
  a : Budget.Plan.Reserve α J
  d : Rate
  old : Problem.constant D E A γ ≤ d.C
  base : 72 * |betaChi| ≤ d.C
  narrow : 4*d.α ≤ Budget.Plan.Grid.tolerance α
  depth : 1/(d.p:ℝ) ≤ a.γ
  wide : 26*a.β ≤ d.α
  l : ℕ
  power : Power d l

/-- Fix the scale parameters before choosing the temperature or the panel. -/
theorem Origin.choose (ht : Current.BoundedTwist) : Nonempty Origin := by
  obtain ⟨α,C,hα,hα',hC,h⟩ := Budget.Plan.Scale.growth_of_current ht
  obtain ⟨E,A,γ,w⟩ := Bridge.calibration_of_current ht
  obtain ⟨D,hD,hf⟩ := Budget.finiteCover_of_twist ht
  have ht' : 0 < Budget.Plan.Grid.tolerance α := by
    have hm := margin_pos hα
    unfold Budget.Plan.Grid.tolerance Budget.Plan.Grid.separation
    positivity
  obtain ⟨J,hj,h₁⟩ := step_exists (lt_min (epsilon_pos hα)
    (div_pos (margin_pos hα) (by norm_num : (0:ℝ) < 16384)))
  obtain ⟨he,hm⟩ := le_min_iff.mp h₁
  let κ := min 1 (Budget.Plan.Grid.tolerance α / 4)
  have hk : 0 < κ := lt_min zero_lt_one (by positivity)
  obtain ⟨a,ha⟩ := Budget.Plan.reserve hα hj hk
  let B := max (Problem.constant D E A γ) (72 * |betaChi|)
  obtain ⟨d,hd,_,hk',hu⟩ := a.rate B 2 hk (min_le_left ..)
  obtain ⟨l,hl⟩ := power_exists d
  have hw : 4 * d.α ≤ Budget.Plan.Grid.tolerance α := by
    rw [hk',mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp (min_le_right ..)
  obtain ⟨ho,hb₀⟩ := max_le_iff.mp hd
  exact ⟨⟨α,C,⟨hα,hα',hC,h⟩,E,A,γ,w,D,hD,hf,J,hj,he,hm,a,d,ho,hb₀,
    hw,hu,ha.trans_eq hk'.symm,l,hl⟩⟩

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Problem

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Problem

section

variable {β : ℝ} {T : ℕ}

open MeasureTheory Finset StatisticalMechanics
open Budget.Plan

variable {ν : Channel.State} {n B q p : ℕ} {M δ m N : ℝ}
    (g : Problem n M δ m B) (hδ : 0 < δ) (i : Fin n)

variable (t : Budget.Plan.Grid β ν g.R N)

theorem center_grid : t.W (g.coreGap hδ i) g.J ⊆ g.center i :=
  Budget.Geometry.region_middle.trans (sdiff_subset_sdiff
    (ball_mono (g.coreGap hδ i).third.le) (ball_mono (g.coreGap hδ i).first.le))

theorem distance_grid : ∀ x ∈ t.W (g.coreGap hδ i) g.J, ∀ y ∈ g.J ∪ g.P,
    3 * (N^(-(4*t.β)) * g.R) ≤ dist x y :=
  fun x hx y hy => (t.distance (g.coreGap hδ i) x hx y hy).trans_eq (dist_eq_norm x y).symm

variable [Coupling β] in
theorem avoids_grid (hm : 1 ≤ m) (hn : m ≤ N) (hl : ((343:ℕ):ℝ)+343 ≤ N)
    (hb : N ≤ m^q)
    (ha : Bridge.Mean β ν (t.law (t.U (g.coreGap hδ i) g.J))
      (g.corridor hδ i).left.band (g.corridor hδ i).right.band
      (fun ω => g.J ∪ t.A (t.U (g.coreGap hδ i) g.J) ω) g.Λ g.R
      (2 / N ^ (Bridge.exponent p (q*4+2)))) :
    (Problem.Avoids β g) hδ i ν (t.law (t.U (g.coreGap hδ i) g.J))
      (t.A (t.U (g.coreGap hδ i) g.J)) (q*4) p 2 := by
  refine ⟨fun _ => measurable_of_countable _,?_,⟨ha.finite,ha.bound.trans ?_⟩⟩
  · intro ω
    obtain ⟨T,ht,he⟩ := g.rect
    obtain ⟨S,hs,hu⟩ := t.count (g.coreGap hδ i) T ht hl he ω
    exact ⟨S,hs,hu.trans (by rw [pow_mul]; exact pow_le_pow_left₀ (zero_le_one.trans t.size.one) hb 4)⟩
  · have h : 0 < m := zero_lt_one.trans_le hm
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
      (pow_pos h _) (pow_le_pow_left₀ h.le hn _)) (sq_nonneg _)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Problem
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell

section

variable {β : ℝ} {T : ℕ}

open Filter Finset StatisticalMechanics MeasureTheory
open Budget.Plan Budget.Plan.Scale

variable {ν : Channel.State} {n B q p s J : ℕ} {M δ m α C : ℝ}

variable (β) in
variable [Coupling β] in
structure Draw (g : Problem n M δ m B) (hδ : 0 < δ) (i : Fin n) (ν : Channel.State)
    (a : Reserve α J) (C : ℝ) (p q s : ℕ) where
  j : ℕ
  mass : (g.R:ℝ) * Thermal.m β ≤ 1
  t : Budget.Plan.Grid β ν g.R (Ramp.ratio g.R j)
  alignment : t.Matches a C j
  selected : Selected ν α C g.L g.R j
  small : Ramp.ratio g.R j ^ s ≤ B
  width : 1/(g.coreGap hδ i).width ≤ Ramp.ratio g.R j ^ t.β
  avoids : (Problem.Avoids β g) hδ i ν (t.law (t.U (g.coreGap hδ i) g.J))
    (t.A (t.U (g.coreGap hδ i) g.J)) q p 2

theorem draws (ht : Current.BoundedTwist) (h : Budget.Plan.UniformGrowth α C) (a : Reserve α J)
    (hh : 0 < step J) (hf : step J ≤ epsilon α) (p s : ℕ) :
    ∃ q : ℕ, ∀ {δ : ℝ} (hδ : 0 < δ), ∀ᶠ m : ℝ in atTop, ∀ᶠ B : ℕ in atTop,
      ∀ (β : ℝ) (ν : Channel.State) [Coupling β], Row β ν →
      ∀ {n : ℕ} {M : ℝ} (g : Problem n M δ m B) (i : Fin n), (g.R:ℝ) * Thermal.m β ≤ 1 →
        Nonempty (Draw β g hδ i ν a C p q s) := by
  obtain ⟨q,hq⟩ := Budget.Plan.Scale.Growth.interval h.pos C s
  let K := Bridge.exponent p (q*4+2)
  refine ⟨q*4, ?_⟩
  intro δ hδ
  obtain ⟨z,hz⟩ := eventually_atTop.mp
    ((Budget.Plan.prepare ht h.pos C a hh hf K 343).and
      ((eventually_ge_atTop (((343:ℕ):ℝ)+343)).and
        ((tendsto_rpow_atTop a.width).eventually_ge_atTop (1/(δ/3)))))
  filter_upwards [hq,eventually_ge_atTop z,eventually_ge_atTop 1] with m he hm hm'
  filter_upwards [he] with B hr
  intro β ν _ hν n M g i hmass
  have hg := h.row β ν hν g.R hmass
  obtain ⟨j,hj,hb,hs⟩ := hr β ν g.R hg g.unit_le _ g.lower g.upper
  have hn := g.lower.trans hj.lower
  obtain ⟨hp,hl,hw⟩ := hz _ (hm.trans hn)
  obtain ⟨T,hT,hJ⟩ := g.rect
  obtain ⟨h₀,h₁⟩ := g.core_sides hδ i
  obtain ⟨t,hmatches,hwidth,hmean⟩ := hp β ν (i := j)
    (g.coreGap hδ i) (g.corridor hδ i) T hg hmass hT rfl
      ((div_le_div_of_nonneg_left zero_le_one (by positivity) (g.core_width hδ i)).trans hw)
      h₀ h₁
  have ha := hmean g.Λ g.room
  rw [← hJ] at ha
  exact ⟨⟨j,hmass,t,hmatches,hj,hs,hwidth,Problem.avoids_grid g hδ i t hm' hn hl hb ha⟩⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell
end
