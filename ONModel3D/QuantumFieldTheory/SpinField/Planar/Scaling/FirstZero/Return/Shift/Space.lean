module

public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Instances.Real.Lemmas

/-! The ultrafilters containing every tail form a closed subspace
of the space of ultrafilters on the natural numbers. An eventual
bound suffices for a real sequence to give a continuous reading. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return

open Filter
open scoped Topology

abbrev Tail := {U : Ultrafilter ℕ // (U : Filter ℕ) ≤ atTop}

instance : Nonempty Tail := ⟨⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩⟩

theorem closed_tail : IsClosed {U : Ultrafilter ℕ | (U : Filter ℕ) ≤ atTop} := by
  have he : {U : Ultrafilter ℕ | (U : Filter ℕ) ≤ atTop} =
      ⋂ s ∈ (atTop : Filter ℕ), {U : Ultrafilter ℕ | s ∈ U} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rfl
  rw [he]
  exact isClosed_iInter fun s => isClosed_iInter fun _ => ultrafilter_isClosed_basic s

instance : CompactSpace Tail := isCompact_iff_compactSpace.mp closed_tail.isCompact

variable {f : ℕ → ℝ} {C : ℝ}

theorem tendsto_limit (h : ∀ᶠ n in atTop, |f n| ≤ C) (U : Tail) :
    Tendsto f (U.val : Filter ℕ) (𝓝 (limUnder (U.val : Filter ℕ) f)) := by
  have hm : Set.Icc (-C) C ∈ U.val.map f := by
    apply Ultrafilter.mem_map.mpr
    exact U.property (h.mono fun n hn => abs_le.mp hn)
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x,hx⟩

theorem continuous_limit (h : ∀ᶠ n in atTop, |f n| ≤ C) :
    Continuous (fun U : Tail => limUnder (U.val : Filter ℕ) f) := by
  refine continuous_iff_continuousAt.mpr fun U => Metric.tendsto_nhds.mpr fun ε hε => ?_
  let x := limUnder (U.val : Filter ℕ) f
  let s := {n | dist (f n) x < ε/2}
  have hs : s ∈ U.val := Metric.tendsto_nhds.mp (tendsto_limit h U) _ (half_pos hε)
  have ho : IsOpen {V : Tail | s ∈ V.val} :=
    (ultrafilter_isOpen_basic s).preimage continuous_subtypeVal
  filter_upwards [ho.mem_nhds hs] with V hv
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply le_of_tendsto ((tendsto_limit h V).dist (tendsto_const_nhds (x := x)))
  exact (show ∀ᶠ n in (V.val : Filter ℕ), dist (f n) x < ε/2 from hv).mono fun _ hn => hn.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return
