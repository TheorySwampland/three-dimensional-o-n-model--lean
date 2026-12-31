module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Open
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ordinary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Path
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace

/-! # Periodic transfer paths with an unmarked interval -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Mark

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Angular (periodNeighbourhood)
open Light.Slab.Angular.Mark (norm_ofFn_prod_le trace_pow_mul_norm_le)
open Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator

/-- A time interval free of marks contributes its positive trace power, while
the remaining steps are bounded by the unmarked transfer norm per step. -/
theorem trace_bound {β : Length.Band} {n : ℕ} {b d : ℕ+} {I : Type*}
    (S : Finset I) (M : I → Mark β n b d) (L : ℕ+) (p : I → ZMod L.val)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → p i = p j →
      Disjoint (M i).support (periodNeighbourhood (M j).support)) {r : ℕ}
    (_hr : 0 < r) (hrL : r ≤ L.val)
    (hgap : ∃ a : ZMod L.val, ∀ i ∈ S, ∀ t : ℕ, t < r → p i ≠ a+t) :
    ‖∑ x : ZMod L.val → Flat.Layer n b d,
      (∏ t, Strip.Flat.layer β n b d (x t) (x (t+1))) *
        ∏ i ∈ S, (M i).read (x (p i)) (x (p i+1))‖ ≤
      ‖Strip.Flat.layer β n b d‖^(L.val-r) * ((Strip.Flat.layer β n b d)^r).trace.re := by
  let K := Strip.Flat.layer β n b d
  let B := edge S M p
  obtain ⟨a, ha⟩ := hgap
  have htrace : (∑ x : ZMod L.val → Flat.Layer n b d,
      (∏ t, K (x t) (x (t+1))) * ∏ i ∈ S, (M i).read (x (p i)) (x (p i+1))) =
        (Cycle.word B).trace := by
    rw [Cycle.trace_word]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [prod_read_edge S M p x (fun j => x (j+1)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact mul_div_cancel₀ _ (Strip.Cycle.layer_ne_zero β n b d (x j) (x (j+1)))
  have hgap' : Cycle.segment B a r = K^r := by
    exact Cycle.segment_eq_pow B a r K fun t ht => edge_empty S M p (a+t) fun i hi => ha i hi t ht
  let V := Cycle.segment B (a+(r : ZMod L.val)) (L.val-r)
  have hseg : Cycle.segment B a L.val = K^r * V := by
    calc
      _ = Cycle.segment B a (r+(L.val-r)) :=
        congrArg (Cycle.segment B a) (Nat.add_sub_of_le hrL).symm
      _ = _ := by rw [Cycle.segment_add, hgap']
  have hV : ‖V‖ ≤ ‖K‖^(L.val-r) :=
    norm_ofFn_prod_le _ _ (fun j => edge_norm S M p _ hsep)
  change ‖_‖ ≤ ‖K‖^(L.val-r) * (K^r).trace.re
  rw [htrace, ← Cycle.trace_segment B a, hseg, mul_comm (‖K‖^(L.val-r))]
  exact (trace_pow_mul_norm_le (Strip.Flat.layer_pos β n b d) r V).trans
    (mul_le_mul_of_nonneg_left hV (Spectrum.trace_pow_nonneg (Strip.Flat.layer_pos β n b d) r))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Mark
end
