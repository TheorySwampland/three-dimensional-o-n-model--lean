module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Selection

/-! A countable family separating the magnetic laws suffices. The
shifted tails themselves may accumulate at a different ultrafilter,
which then carries exactly the same law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return

open Filter
open Scaling.FirstZero.Return (Tail)
open Scaling.FirstZero.Orbit (Cycle)
open scoped Topology

def Repeats (F : Tail → FieldLaw 2) (U : Tail) (v : ℕ → Tail) (L : Tail) : Prop :=
  ∃ W : Tail, Tendsto v (L.val : Filter ℕ) (𝓝 W) ∧ F W = F U

structure Carries (F : Tail → FieldLaw 2) (q : Cycle) : Prop where
  inward : Repeats F q.main q.down q.inward
  outward : Repeats F q.main q.up q.outward

variable {F : Tail → FieldLaw 2} {B : ℕ → Tail → ℝ} {U L : Tail} {v : ℕ → Tail}

theorem repeats (hb : ∀ k, Continuous (B k))
    (hc : ∀ U V, (∀ k, B k U = B k V) → F U = F V)
    (ht : ∀ k, Tendsto (fun n => B k (v n)) (L.val : Filter ℕ) (𝓝 (B k U))) :
    Repeats F U v L := by
  obtain ⟨W,_,hw⟩ := isCompact_univ.ultrafilter_le_nhds' (L.val.map v) (Filter.univ_mem)
  rw [Ultrafilter.coe_map] at hw
  refine ⟨W,hw,hc W U fun k => ?_⟩
  exact tendsto_nhds_unique (((hb k).tendsto W).comp (show Tendsto v _ _ from hw)) (ht k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return
