module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Definition
public import Mathlib.Topology.Order.LiminfLimsup

/-! The charge need only appear on one realizing filter in
`temperature/window.md` (3). The lattice index can be the projection
from an iterated filter for the two auxiliary wall limits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring

open Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {j : ι → ℕ} {L : ℝ}

/-- The fixed-dose pairing has an ordinary limit. The cut estimate of
Fl12 and the vanishing of one wall in Do3 use only the chosen filter.
The error and both wall readings may depend on every auxiliary index. -/
structure Wall (l : Filter ι) (j : ι → ℕ) (L : ℝ) (E : ℕ → ℝ) : Prop where
  converges : ∃ a, Tendsto E atTop (𝓝 a)
  cut : ∃ F G err : ι → ℝ,
    (∀ᶠ i in l, L ≤ min (F i) (G i) + E (j i) + err i) ∧
    (Tendsto F l (𝓝 0) ∨ Tendsto G l (𝓝 0)) ∧ Tendsto err l (𝓝 0)

namespace Wall

variable [l.NeBot] {E : ℕ → ℝ}

/-- Only the smaller wall charge is paid. A single vanishing wall
suffices to give a lower bound for the ordinary pairing limit. -/
theorem limit (w : Wall l j L E) (hj : Tendsto j l atTop) :
    ∃ a, L ≤ a ∧ Tendsto E atTop (𝓝 a) := by
  obtain ⟨a, ha⟩ := w.converges
  obtain ⟨F, G, err, hcut, hwall, herr⟩ := w.cut
  have hpay : ∃ W : ι → ℝ, Tendsto W l (𝓝 0) ∧ ∀ i, min (F i) (G i) ≤ W i := by
    rcases hwall with hF | hG
    · exact ⟨F, hF, fun _ => min_le_left _ _⟩
    · exact ⟨G, hG, fun _ => min_le_right _ _⟩
  obtain ⟨W, hW, hmin⟩ := hpay
  refine ⟨a, ?_, ha⟩
  have h := (hW.add (ha.comp hj)).add herr
  rw [zero_add, add_zero] at h
  refine ge_of_tendsto h ?_
  filter_upwards [hcut] with i hi
  exact hi.trans (add_le_add_left (add_le_add_left (hmin i) _) _)

/-- Uniform lower tests on an entire dose interval using the weakest
graph at its upper endpoint. The endpoint is fixed before taking limits. -/
theorem eventually_lower {P : ℝ → ℕ → ℝ} {B x : ℝ}
    (w : Wall l j L (P B)) (hj : Tendsto j l atTop)
    (hmono : ∀ᶠ i in atTop, ∀ q ∈ Set.Icc 0 B, P B i ≤ P q i) (hx : x < L) :
    ∀ᶠ i in atTop, ∀ q ∈ Set.Icc 0 B, x < P q i := by
  obtain ⟨a, ha, ht⟩ := w.limit hj
  filter_upwards [hmono, ht.eventually_const_lt (hx.trans_le ha)] with i hi hi'
  exact fun q hq => hi'.trans_le (hi q hq)

/-- Moving or edgewise doses may be compared with the constant
weakening. An eventual upper bound on the moving pairing suffices
to read its real liminf. -/
theorem le_liminf {P : ℕ → ℝ} (w : Wall l j L E) (hj : Tendsto j l atTop)
    (hmono : E ≤ᶠ[atTop] P) (hb : IsBoundedUnder (· ≤ ·) atTop P) :
    L ≤ liminf P atTop := by
  obtain ⟨a, ha, ht⟩ := w.limit hj
  exact ha.trans <| ht.liminf_eq.ge.trans <|
    liminf_le_liminf hmono ht.isBoundedUnder_ge hb.isCoboundedUnder_ge

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring
