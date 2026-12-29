module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Column.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Separated
public import UniqueCFT.Entropy.Inner.Far.Bottom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One separated pair pays for the lower part of the shoulder
column. The two moving windows telescope after translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Column

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open Window.Pulse

open UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

variable {S : Finset Sweep.Site → ℝ} {M C d : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {P Q : Set ℂ}

open UniqueCFT.Entropy.Sweep.Inner.Far
open UniqueCFT.Entropy.Sweep.Inner.Far.Column

variable {g : UniqueCFT.Entropy.Sweep.Inner.Far.Column} {r e : ℝ}

open Crown (price price_nonneg separated_budget)

private def layout (hv : g.Valid) : UniqueCFT.Geometry.Crown.Layout where
  X := g.N
  d := g.N/10
  δ := g.N/1000
  s := 0
  c := 1
  R := 10*g.L
  positive := div_pos hv.scale (by norm_num)
  thin := by linarith only [hv.scale]
  wide := by linarith only [hv.scale]
  room := by linarith only [hv.scale,hv.order_end,hv.far_end]
  sine := le_rfl
  small := by norm_num
  cosine := by norm_num
  upper := le_rfl
  unit := by norm_num

private theorem apart (hv : g.Valid) (hr : g.N ≤ r) :
    (layout hv).Separated (g.P r) (g.V r) := by
  intro z hz
  refine ⟨(hv.box_norm (hv.scale.le.trans hr) hz.1).trans ?_,fun _ hw => hv.P_V_sep hr hz hw⟩
  change 13*g.L ≤ 2*(10*g.L)
  linarith only [hv.length_pos]

private theorem layout_ratio (hv : g.Valid) :
    (1+(layout hv).R/(layout hv).δ)^2 ≤ 10001^2 * (reach g.b)^2 := by
  have h₀ := hv.scale
  have hu : 1 ≤ reach g.b := one_le_rpow_of_pos_of_le_one_of_nonpos hv.edge.1
    hv.b_small (by norm_num : -(1/3 : ℝ) ≤ 0)
  have he : (layout hv).R/(layout hv).δ = 10000 * reach g.b := by
    change 10 * (g.N * reach g.b) / (g.N / 1000) = _
    field_simp
    ring
  rw [he, ← mul_pow]
  exact pow_le_pow_left₀ (by linarith only [hu]) (by linarith only [hu]) _

theorem exists_bottom_bound (h : Tube.Box S U R) (hs : StripEntropy S M) (hc : 0 ≤ C)
    (hw : ∀ᵐ ω ∂law, Tube.Box.Bound U R ω C d) :
    ∃ E : ℝ, 0 < E ∧ ∀ g : UniqueCFT.Entropy.Sweep.Inner.Far.Column, g.Valid →
      ∃ G : ℝ → ℝ, IntervalIntegrable G volume g.N (2*g.N) ∧
        (∀ r ∈ Icc g.N (2*g.N), 0 ≤ G r ∧
          mutualCost S (g.D r ∪ g.U r) (g.V r) - mutualCost S (g.D r) (g.V r) ≤ G r) ∧
        (∫ r in g.N..2*g.N, G r) ≤ E * g.ρ * (reach g.b)^2 := by
  let F := 1600*(3*price M C d)
  have hF : 0 ≤ F := mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (price_nonneg hc _ _))
  refine ⟨12*(F+1)*10001^2,by positivity,fun g hv => ?_⟩
  have hu (r : ℝ) (hr : r ∈ Icc g.N (2*g.N+12*g.ρ)) :
      mutualCost S (g.P r) (g.V r) ≤ (F+1) * (10001^2 * (reach g.b)^2) := by
    have hb := hw.mono fun _ hw' => separated_budget h hs.site hc hw' (apart hv hr.1)
    refine (mutual_le_of_budget h (g.window_P r) (hv.window_V r) hb).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (layout_ratio hv) (sq_nonneg _)
      (by positivity)
  obtain ⟨G,hi,hg,he⟩ := hv.column_pair.estimate hs.submod hs.translate hs.nonneg hu
  exact ⟨G,hi,hg,he.trans_eq (by ring)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Column
end
