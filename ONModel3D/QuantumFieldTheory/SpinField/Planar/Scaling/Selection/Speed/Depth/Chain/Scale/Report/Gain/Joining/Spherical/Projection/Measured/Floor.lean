module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Cover
import Mathlib.Tactic.Positivity

/-! Select a simultaneous budget after accounting for the
spherical and local charges on both signed components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Tower
open QFTInfra.Foundation (Point)

namespace Measured

variable {I E W E' W' G : Type} [TopologicalSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x v : I} {N n b : ℕ} {γ δ σ k e c C R K H D τ : ℝ}
    {f : Course I E W} {g : Course I E' W'}

theorem budget (hf : f.Printed x N γ) (hg : g.Printed x N δ)
    (hn : 1 < N) (hs : 0 < σ) (hc₀ : 0 < c)
    (k D H R R' : ℝ) :
    ∃ r : Cost k, D ≤ r.D ∧ 4*r.C ≤ r.K ∧ r.c ≤ c ∧ ∀ᶠ n : ℕ in atTop,
      r.Good (N^n) σ ∧ ∀ e > (0:ℝ), ∀ᶠ v in 𝓝 x,
        Cover f (N^n) n v γ r.c r.C r.K e H R ∧
        Cover g (N^n) n v δ r.c r.C r.K e H R' := by
  obtain ⟨L,t,ht,C,hC,h⟩ := hf.initial
  obtain ⟨L',t',ht',C',_,h'⟩ := hg.initial
  let a := min (min t t') (min c 4)
  let B := max (max C C')
    (max (Carrier.charge f.s R H (2*C)) (Carrier.charge g.s R' H (2*C')))
  let P := max D (k^2*B)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨κ,hκ,K,hK,hb,hw⟩ := room P B (max (max L L') (max k (4*B))) ha hs
  obtain ⟨hr,hk⟩ := max_le_iff.mp hK
  have hz : C ≤ B := (le_max_left ..).trans (le_max_left ..)
  let r : Cost k := ⟨a,κ,B,K,P,ha,(min_le_right ..).trans (min_le_right ..),hκ,
    hC.trans hz,(le_max_left ..).trans hk,hb,le_max_right ..⟩
  refine ⟨r,le_max_left ..,(le_max_right ..).trans hk,
    (min_le_right ..).trans (min_le_left ..),?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hn).eventually hw,
    h K (le_trans (le_max_left ..) hr),h' K (le_trans (le_max_right ..) hr)] with n hw₀ h₀ h₁
  refine ⟨⟨pow_pos (zero_lt_one.trans hn) _,hw₀⟩,fun e he => ?_⟩
  filter_upwards [h₀ e he,h₁ e he] with v hv hv'
  exact ⟨cover hv hz ((le_max_left ..).trans (le_max_right ..))
    ((min_le_left ..).trans (min_le_left ..)),
    cover hv' ((le_max_right ..).trans (le_max_left ..))
      ((le_max_right ..).trans (le_max_right ..)) ((min_le_left ..).trans (min_le_right ..))⟩

end Measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
