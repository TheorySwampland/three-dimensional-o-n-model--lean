module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Tail
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Maximum
import Mathlib.Tactic.Ring

/-! A Gaussian upper tail for one entire real noise column under
the tilted mesh law. The constants depend on the inverse temperature
and are uniform in the graph, the tilt and the number of mesh steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation

open MeasureTheory Four.Stream

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] {G : Graph N V E} {t : E → ℝ}
  {m : ℕ} {Δ b L : ℝ}

theorem maximum_tail (i : Index E) (h : Radial.Control G t m Δ i.1.1.1)
    (hb : 0 < b) (hb' : b ≤ 1) (hm : (m:ℝ)*Δ ≤ b) (hs : b ≤ Buffer.threshold G.β)
    (hL : 0 ≤ L) :
    (Tilted.law G t m Δ).real {ω | L * √b ≤ Mesh.maximum ω.2 i} ≤
      4 * √(Buffer.constant G.β) * Real.exp (-(Outside.decay G.β/8)*L^2) := by
  have := Tilted.probability G h.ht h.size h.short
  have hc := center_tail h (hm.trans hs) (div_nonneg hL zero_le_two) i.1.2
  have hz := tail h hb hm hs (div_nonneg hL zero_le_two) (i.1.1.2,i.1.2)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hc hz).trans_eq ?_))
  · exact fun ω hω => maximum_cases G i h.size hb hb' hm ω hω
  ring_nf

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation
end
