module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform polynomial control of the information density before
opening any candidate block, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open Critical NonGaussian Filter
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report
open Budget.Plan Budget.Plan.Scale

variable {ν : Channel.State} {n B p q s J : ℕ} {M δ m N α C : ℝ}
    {a : Reserve α J} {g : Problem n M δ m B} {i : Fin n} {hδ : 0 < δ}

namespace Draw
open Scaling.Equator.Window.Ramp.Shell.Draw

variable [Coupling β] (w : Draw β g hδ i ν a C p q s)

def W := w.t.W (g.coreGap hδ i) g.J
def U := w.t.U (g.coreGap hδ i) g.J

theorem center : w.W ⊆ g.center i :=
  (Problem.center_grid g) hδ i w.t

theorem ring : w.W ⊆ g.ring i :=
  w.center.trans (g.middle_seen hδ i)

theorem local_box : w.W ⊆ move g.y (box (2*g.R)) := by
  have he : ball g.y g.R 2 = move g.y (box (2*g.R)) := by
    have h : ⌊(2:ℝ)*g.R⌋₊ = 2*g.R := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using Nat.floor_natCast (R := ℝ) (2*g.R)
    rw [ball,h]
  rw [← he]
  exact w.center.trans (sdiff_subset.trans (ball_mono (g.coreGap hδ i).two))

theorem room : w.W ⊆ g.W := w.local_box.trans g.core

theorem selected_ratio : m ≤ Ramp.ratio g.R w.j := g.lower.trans w.selected.lower

theorem upper_rate (hν : Row β ν) (hb : 0 < B) (hm : 0 ≤ M) :
    M * g.L / boxSum ν B ≤ (M * (4*slidingConstant)) *
      (precision w.t.α ν g.R w.t.r / boxSum ν g.R) := by
  rw [w.alignment.growth,w.alignment.radius,mul_div_assoc,mul_assoc M]
  exact mul_le_mul_of_nonneg_left
    ((Budget.Plan.Scale.Selected.compare w.selected) hν g.unit_le ((Problem.scale g) hν hb)).2 hm

theorem lower_rate (hν : Row β ν) (hb : 0 < B) :
    precision w.t.α ν g.R w.t.r / boxSum ν g.R ≤ 2 * C^2 * (g.L / boxSum ν B) := by
  rw [w.alignment.growth,w.alignment.radius]
  exact ((Budget.Plan.Scale.Selected.compare w.selected) hν g.unit_le ((Problem.scale g) hν hb)).1

end Draw

private theorem fee_power {K L h : ℝ} (hh : 0 < h)
    (hm : 0 ≤ M) (hl : 0 ≤ L) (hn : 2 ≤ N)
    (hk' : K ≤ N) (hm' : M ≤ N) (hl' : L ≤ N) (hh' : 1/h ≤ N) :
    K * (1+M*L)^2 * (1/h)^3 ≤ N^10 := by
  have he : 1 ≤ N := one_le_two.trans hn
  have hz : 0 < N := zero_lt_one.trans_le he
  have hu : 1 + M*L ≤ N^3 := by
    have h₁ : M*L ≤ N^2 := by rw [sq]; exact mul_le_mul hm' hl' hl hz.le
    calc
      _ ≤ N^2 + N^2 := add_le_add (one_le_pow₀ he) h₁
      _ = 2 * N^2 := (two_mul _).symm
      _ ≤ N * N^2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
      _ = N^3 := by ring
  calc
    _ ≤ N * (N^3)^2 * N^3 := mul_le_mul
      (mul_le_mul hk' (pow_le_pow_left₀ (by positivity) hu 2) (sq_nonneg _) hz.le)
      (pow_le_pow_left₀ (by positivity) hh' 3) (by positivity) (by positivity)
    _ = N^10 := by ring

theorem bills (ht : Current.BoundedTwist) :
    ∀ᶠ m : ℝ in atTop, ∀ {M : ℝ}, 1 ≤ M → M ≤ m →
      ∀ (β : ℝ) (ν : Channel.State) [Coupling β] {n B : ℕ} {δ : ℝ} {g : Problem n M δ m B} {i : Fin n} {hδ : 0 < δ}
        {α C : ℝ} {J p q s : ℕ} {a : Reserve α J} (w : Draw β g hδ i ν a C p q s),
        0 < B → ∀ u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n),
        (Problem.budget β g) (boxSum ν B) i u w.W ≤ Ramp.ratio g.R w.j ^ 10 ∧
        ∀ e : Set White.Sample,
          (∫ z in e, max (Budget.Centered.increment β (Problem.μ β g) (boxSum ν B) g.W g.J g.P w.W
            (g.retained i u w.W) z) 0 ∂White.law (Problem.μ β g) (boxSum ν B)) ≤
            Ramp.ratio g.R w.j ^ 10 * Real.sqrt ((White.law (Problem.μ β g) (boxSum ν B)).real e) := by
  obtain ⟨K,_,h⟩ := Problem.cost_of_twist ht
  filter_upwards [eventually_ge_atTop K] with m hm M hm' hm''
  intro β ν _ n B δ g i hδ α C J p q s a w hb u hu
  have hν := w.t.resolution.growth.free
  have hmass := Length.window_mono (Length.in_band hν.band) g.unit_le w.mass
  have hl := zero_le_two.trans w.selected.large
  have hM := zero_le_one.trans hm'
  have h₁ := w.selected_ratio
  obtain ⟨hh,hb',ht',_⟩ := w.t.size.clearance
  obtain ⟨hc,he⟩ := h β ν hν g hb hmass hh hb' (mul_nonneg hM hl) _ (g.retained_fits i hu w.W)
    g.P_local w.local_box ((Problem.distance_grid g) hδ i w.t)
  have hu' := fee_power hh hM hl (w.selected.large.trans w.selected.lower)
    (hm.trans h₁) (hm''.trans h₁) w.selected.lower (ht'.trans (by
      have hx := Real.rpow_le_rpow_of_exponent_le w.t.size.one
        (by linarith only [w.t.size.small] : 4*w.t.β ≤ 1)
      simpa only [Real.rpow_one] using hx))
  rw [(Problem.budget_eq g)]
  exact ⟨hc.trans hu', fun e => (he e).trans
    (mul_le_mul_of_nonneg_right hu' (Real.sqrt_nonneg _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell
end
