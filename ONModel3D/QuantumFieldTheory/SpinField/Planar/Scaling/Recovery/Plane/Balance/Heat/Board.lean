module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Prices
import Mathlib.Tactic.Positivity

/-! Uniform simultaneous heat expansions of all four reflections on
both physical angular densities. The same coefficient in the factor
bound works for every positive multiplier exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Filter StatisticalMechanics Pressure
open scoped Classical

set_option synthInstance.maxSize 2048

theorem faces {C : ℝ} (hC : 0 < C) :
    ∃ K ≥ (0:ℝ), ∀ {ε s : ℝ}, 0 < ε → 0 < s →
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (d a b c t : ℕ+) (L g : ℕ),
      R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R ≤ c → c.val ≤ C*R.val →
      R ≤ t → t.val ≤ C*R.val →
      8 ∣ d.val → 8 ∣ a.val → 8 ∣ b.val → 8 ∣ c.val →
      t.val = 2*L+2*g → R.val ≤ L → R.val ≤ g →
    ∀ᶠ n in atTop,
      Heat.Faces (Thermal.Joint.Four.inside d a b c L g n t) K R.val s ε ∧
      Heat.Faces (Thermal.Joint.Four.outside d a b c L g n t) K R.val s ε := by
  obtain ⟨K,hK,h⟩ := ready
  refine ⟨K*C+3,by positivity,?_⟩
  intro ε s hε hs
  obtain ⟨B,hB,hscale⟩ := comparison hC hs
  have hu : 0 < min 1 (ε/4) := lt_min zero_lt_one (by positivity)
  filter_upwards [hscale (h hB hu)] with R hR d a b c t L g hd hD ha hA hb hb' hc hc'
    ht ht' _ da db dc htg hl hg
  obtain ⟨m,hr,hm,hB',hQ⟩ := hR
  let l : ℕ+ := ⟨L,R.pos.trans_le hl⟩
  exact hQ.modes hK hC hs hε (min_le_left _ _) (min_le_right _ _)
    hr hm hB' d a b c t l g hd hD ha hA hb hb' hc hc' ht ht' da db dc htg hl hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
