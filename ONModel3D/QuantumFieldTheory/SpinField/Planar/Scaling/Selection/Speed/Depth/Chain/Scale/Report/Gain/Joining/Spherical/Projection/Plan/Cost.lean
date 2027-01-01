module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Plan.Course
import Mathlib.Tactic.Positivity

/-! A common cell selection and bound for the background and source
response. The same choice works for all admissible grid depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point)

namespace Tower

variable {I E W E' W' : Type} [TopologicalSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {x : I} {N : ℕ} {γ δ σ k e c C R K μ D τ a : ℝ}

structure Cost (k : ℝ) where
  c : ℝ
  κ : ℝ
  C : ℝ
  K : ℝ
  D : ℝ
  positive : 0 < c
  small : c ≤ 4
  density : 0 < κ
  floor : 1 ≤ C
  unit : k ≤ K
  inverse : budget C κ ≤ K
  high : k^2*C ≤ D

namespace Cost

variable (r : Cost k)

def Good (b : ℕ) (σ : ℝ) :=
  0 < b ∧ Nonempty (Choice b r.c r.κ) ∧ Room b r.D σ r.K

theorem good_budget {b : ℕ} (h : r.Good b σ) (hk : 0 ≤ k) (hμ : 24 ≤ μ) (ha : 0 < a)
    (ht : τ ∈ Set.Icc (0:ℝ) (log 2)) (hσ : 0 < σ) (hγ : 6*σ ≤ γ-3) :
    Budget b γ r.c r.κ r.C k r.K μ r.D σ τ a :=
  ⟨h.1,hk,r.unit,r.inverse,r.high,r.density,r.positive.le,hμ,ha,ht.1,ht.2,hσ,hγ,h.2.2⟩

end Cost

namespace Course

variable {f : Course I E W} {g : Course I E' W'}

theorem common (hf : f.Printed x N γ) (hg : g.Printed x N δ)
    (hn : 1 < N) (hs : 0 < σ) (k D : ℝ) :
    ∃ r : Cost k, D ≤ r.D ∧ ∀ᶠ n : ℕ in atTop,
      r.Good (N^n) σ ∧ ∀ e > (0:ℝ), ∀ᶠ v in 𝓝 x,
        f.Fits (N^n) n v γ r.c r.C r.K e ∧ g.Fits (N^n) n v δ r.c r.C r.K e := by
  obtain ⟨R,c,hc,C,hC,h⟩ := hf.initial
  obtain ⟨R',c',hc',C',_,h'⟩ := hg.initial
  let a := min (min c c') 4
  let B := max C C'
  let P := max D (k^2*B)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨κ,hκ,K,hK,hb,hw⟩ := room P B (max (max R R') k) ha hs
  obtain ⟨hr,hk⟩ := max_le_iff.mp hK
  let r : Cost k := ⟨a,κ,B,K,P,ha,min_le_right ..,hκ,hC.trans (le_max_left ..),hk,hb,le_max_right ..⟩
  refine ⟨r,le_max_left ..,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hn).eventually hw,
    h K (le_trans (le_max_left ..) hr),h' K (le_trans (le_max_right ..) hr)] with n hw₀ h₀ h₁
  refine ⟨⟨pow_pos (zero_lt_one.trans hn) _,hw₀⟩,fun e he => ?_⟩
  filter_upwards [h₀ e he,h₁ e he] with v hv hv'
  exact ⟨hv.change ((min_le_left ..).trans (min_le_left ..)) (le_max_left ..),
    hv'.change ((min_le_left ..).trans (min_le_right ..)) (le_max_right ..)⟩

end Course

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
