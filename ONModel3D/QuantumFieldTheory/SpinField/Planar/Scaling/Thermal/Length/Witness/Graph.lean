module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row

/-! A violation of the ordinary cost has a concrete witness on the
given finite graph. The graph, the two roots and the remaining times
can all be fixed before the one-site field is made small. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Arrival Critical Filter NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Packing (Cost density density_pos)
open scoped Topology

structure Witness (β : Band) (A : ℝ) (N L i : ℕ) where
  q : ↥(box N) → ℝ
  z : Site
  a : ↥(box N)
  b : ↥(box N)
  M : ℝ
  clear : Linear.Clear q z (L*2^i)
  left : ¬ cube z (L*2^i) a
  right : ¬ cube z (L*2^i) b
  nonneg : 0 ≤ M
  bound : ∀ x, cube z (3*2^i) x →
    response (freeGraph (in_band β.property).1.le (box N)) q b x ≤ M
  strict : A * Linear.mean (in_band β.property).1.le q a z (3*2^i) * M <
    (visit (freeGraph (in_band β.property).1.le (box N)) q a b
      (cube z (2^i))).toReal * density β i

namespace Witness

variable {β : Band} {A : ℝ} {N L i : ℕ}

theorem exists_of_failure (h : ¬ Cost (in_band β.property) A N L i) :
    Nonempty (Witness β A N L i) := by
  by_contra hn
  apply h
  intro q z hq a b ha hb M hM hm
  by_contra! hu
  have hd := density_pos (in_band β.property) i
  have hg : 0 < g β i := free_axial_pos (in_band β.property).1 _
  apply hn
  refine ⟨⟨q,z,a,b,M,hq,ha,hb,hM,hm,?_⟩⟩
  apply lt_of_mul_lt_mul_right _ hg.le
  refine lt_of_eq_of_lt ?_ ((mul_lt_mul_of_pos_right hu hd).trans_eq (by ring))
  field_simp

theorem no_probe (w : Witness β A N L i) :
    ¬ Source.Probe (freeGraph (in_band β.property).1.le (box N)) w.q w.a w.b
      (cube w.z (2^i)) (cube w.z (3*2^i)) (density β i)
      (A * Linear.mean (in_band β.property).1.le w.q w.a w.z (3*2^i)) :=
  fun h => w.strict.not_ge (h.remove w.clear.nonneg (density_pos (in_band β.property) i).le
    w.nonneg w.bound)

/-- Every sufficiently small positive field clock gives a violation,
with the physical hit occurring before the first arrival at the ghost. -/
theorem field (w : Witness β A N L i) {δ : ℝ} (hδ : 0 < δ) :
    let G := Source.added (freeGraph (in_band β.property).1.le (box N)) w.b
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ f > (0:ℝ), f ≤ δ * Real.sqrt t ∧
      (∀ x, cube w.z (3*2^i) x → response G (Source.table w.q t) (some x) none ≤ f) ∧
      A * Linear.mean (in_band β.property).1.le w.q w.a w.z (3*2^i) * f <
        (Weak.reach G (Source.table w.q t) (some w.a) none
          (Source.physical (cube w.z (2^i)))).toReal * density β i := by
  have hn := w.no_probe
  unfold Source.Probe at hn
  push Not at hn
  exact hn δ hδ

end Witness
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
