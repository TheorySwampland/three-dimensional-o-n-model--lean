module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Side.Fees
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Column.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Column.Bottom
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Column.Bottom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Use common prices for the side and bottom of every thermal column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Side

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open Equator.Window.Pulse

open UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
open UniqueCFT.Entropy.Sweep.Inner.Far UniqueCFT.Entropy.Sweep.Inner.Far.Column
open Equator.Loop.Probe.Straight.Side.Column
open Equator.Loop.Probe.Straight.Crown (price price_nonneg separated_budget)

variable {C d : ℝ}

private theorem side_bound (a : Panels C d) :
    ∃ E : ℝ, 0 < E ∧ ∀ τ : Length.Band, ∀ g : UniqueCFT.Entropy.Sweep.Inner.Far.Column, g.Valid →
      g.φ = g.floorCurve → ∀ r ∈ Icc g.N (2*g.N), sideCost (Surface.entropy τ) g r ≤
        E * (g.b^(-(1/8):ℝ) + Sweep.excess (Surface.entropy τ) (g.N/1000) (2*(g.N/1000)) +
          Sweep.excess (Surface.entropy τ) g.ρ (2*g.ρ)) := by
  obtain ⟨F,hF,hb⟩ := column_fees C d
  refine ⟨16*F+2,by positivity,fun τ g hv hφ r hr => ?_⟩
  have hs := Surface.strip τ
  have hh : ∀ᵐ ω ∂UniqueCFT.Entropy.Sweep.law, Fees g r Equator.Plane.layer (Surface.record τ) ω (F * g.b ^ (-(1/8):ℝ)) :=
    (a.bound τ).mono fun ω hω _ _ hp => hb τ ω hω g hv r hp
  refine (side_average (Surface.partition τ) hs hv hr hφ hh).trans ?_
  have he (a : ℝ) (ha : 0 < a) : 0 ≤ Sweep.excess (Surface.entropy τ) a (2*a) :=
    excess_nonneg hs.submod hs.translate hs.nonneg _ (mul_pos two_pos ha).le
  linarith only [mul_nonneg hF.le (he (g.N/1000) (div_pos hv.scale (by norm_num))),
    mul_nonneg hF.le (he g.ρ hv.depth_pos),Real.rpow_pos_of_pos hv.edge.1 (-(1/8):ℝ)]

private theorem bottom_bound (a : Panels C d) :
    ∃ E : ℝ, 0 < E ∧ ∀ τ : Length.Band, ∀ g : UniqueCFT.Entropy.Sweep.Inner.Far.Column, g.Valid →
      ∃ G : ℝ → ℝ, IntervalIntegrable G volume g.N (2*g.N) ∧
        (∀ r ∈ Icc g.N (2*g.N), 0 ≤ G r ∧
          mutualCost (Surface.entropy τ) (g.D r ∪ g.U r) (g.V r) - mutualCost (Surface.entropy τ) (g.D r) (g.V r) ≤ G r) ∧
        (∫ r in g.N..2*g.N, G r) ≤ E * g.ρ * (reach g.b)^2 := by
  let F := 1600*(3*price siteBound C d)
  have hF : 0 ≤ F := mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (price_nonneg a.nonneg _ _))
  refine ⟨12*(F+1)*10001^2,by positivity,fun τ g hv => ?_⟩
  have h := Surface.partition τ
  have hs := Surface.strip τ
  have hu (r : ℝ) (hr : r ∈ Icc g.N (2*g.N+12*g.ρ)) :
      mutualCost (Surface.entropy τ) (g.P r) (g.V r) ≤ (F+1) * (10001^2 * (reach g.b)^2) := by
    have hb := (a.bound τ).mono fun _ hw' => separated_budget h hs.site a.nonneg hw' (apart hv hr.1)
    refine (mutual_le_of_budget h (g.window_P r) (hv.window_V r) hb).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (layout_ratio hv) (sq_nonneg _)
      (by positivity)
  obtain ⟨G,hi,hg,he⟩ := hv.column_pair.estimate hs.submod hs.translate hs.nonneg hu
  exact ⟨G,hi,hg,he.trans_eq (by ring)⟩

open UniqueCFT.Selection.WingMotion
open Equator.Loop.Time.Solo.Side
open Equator.Loop.Probe.Straight.Side.Sector (farLog armLength)

theorem thermal_column (a : Panels C d) :
    ∃ K ≥ (0:ℝ), ∀ τ : Length.Band, ∀ β ∈ Ioc (0:ℝ) (1/1000000), ∀ b ∈ Ioc 0 (β/4), ∀ x,
      (∫ z in Icc x (x+log 2), shellLog (Surface.entropy τ) (armLength 8) β b z) ≤
        K*reading (Tube.arm (Surface.entropy τ) 1) b x*b^(1/8:ℝ) +
          (2*b*(8/β))*(∫ z in Icc x (x+log 2), farLog (Surface.entropy τ) (1/128) β z) := by
  obtain ⟨E,hE,hside⟩ := side_bound a
  obtain ⟨D,hD,hbottom⟩ := bottom_bound a
  refine ⟨120000*E+4*D+2,by positivity,fun τ β hβ b hb x => ?_⟩
  have hs := Surface.strip τ
  have hf := Surface.entropy_reflection τ
  have he := Surface.Rim.exterior τ
  let g := Inner.Far.Column.actual (exp x) β b
  have hv : g.Valid := Inner.Far.Column.actual_valid (exp_pos x) hβ hb
  obtain ⟨G,hi,hg,hc'⟩ := hbottom τ g hv
  obtain ⟨hj,hh⟩ := hv.layer_charge hs he hf (hside τ g hv (Inner.Far.Column.actual_floor _ _ _))
    hi hg hc'
  have hp := hb.1
  have hA : 1 ≤ reading (Tube.arm (Surface.entropy τ) 1) b x := by
    have ha := arm_nonneg hs (x+log (1/1000))
    have hd := arm_nonneg hs (x+delay b)
    have ht := arm_nonneg hs (x+log 2)
    rw [Equator.Loop.Time.Solo.Side.reading]
    linarith only [mul_nonneg (by positivity : 0 ≤ 2*b^(1/8:ℝ)) ha,
      mul_nonneg (by positivity : 0 ≤ 2*b^(1/8:ℝ)) hd,ht]
  refine (Equator.Loop.Probe.Straight.Side.Sector.shell_window hs hf he hβ hb x _ hj hh).trans
    (add_le_add (Equator.Loop.Probe.Straight.Side.collect hv hE.le hD.le hA ?_ ?_) le_rfl)
  · rw [hv.depth_eq]
    exact first hs hp x
  exact terminal hs ⟨hp,hv.b_small⟩ x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Side
end
