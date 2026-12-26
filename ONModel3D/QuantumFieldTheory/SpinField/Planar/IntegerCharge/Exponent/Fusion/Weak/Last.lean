module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Moving

/-! An ultrafilter refining the joint limit determines an end by its
first projection. Agreement at every end therefore yields the full
limit, even as both shapes move with the radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

open Scaling Scaling.Collision Filter
open Estimate (Pair)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {P Q : Pair}

theorem full (h : Quad.Data ν S z μ Δ α) {K : Pair → Pair → ℝ}
    (he : ∀ A : End, ∀ P Q : Pair, Safe P → Safe Q → first ν z α A P Q = K P Q)
    (hp : Safe P) (hq : Safe Q) :
    Tendsto (fun a : ℝ × (Pair × Pair) => Ordered.m ν z α a.1 a.2.1 a.2.2)
      ((𝓝[>] 0) ×ˢ 𝓝 (P,Q)) (𝓝 (K P Q)) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have hr : Tendsto Prod.fst (U : Filter (ℝ × Pair × Pair)) (𝓝[>] 0) :=
    tendsto_fst.mono_left hU
  have hs : Tendsto Prod.snd (U : Filter (ℝ × Pair × Pair)) (𝓝 (P,Q)) :=
    tendsto_snd.mono_left hU
  let A : End := ⟨U.map Prod.fst, hr⟩
  have ha : Tendsto Prod.fst (U : Filter (ℝ × Pair × Pair)) A.F := tendsto_map
  rw [← he A P Q hp hq]
  exact moving h (A := A) ha hs.fst_nhds hs.snd_nhds hp hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak
