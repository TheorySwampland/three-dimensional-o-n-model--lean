module

public import UniqueCFT.Entropy.WordTransport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Weak
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Bounded sequences in a closed range remain in that range in the weak limit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin

open Filter Set
open Scaling.Equator.Loop.Time
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

/-- It is enough to test a bounded sequence against the orbit of a cyclic vector
to place its weak limit in the range of an isometric embedding. -/
theorem range_of_cyclic {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (j : E →ₗᵢ[ℂ] H) {M : VonNeumannAlgebra H} {Ω : H} (hc : Cyclic M Ω)
    {v : H} (c : ℕ → H) (hb : ∀ n, ‖c n‖ ≤ 1) (hm : ∀ n, c n ∈ Set.range j)
    (h : ∀ A ∈ M, Tendsto (fun n => inner ℂ (A Ω) (c n)) atTop
      (𝓝 (inner ℂ (A Ω) v))) :
    v ∈ Set.range j := by
  let Δ (n : ℕ) := c n - v
  have hΔ (n : ℕ) : ‖Δ n‖ ≤ 1 + ‖v‖ :=
    (norm_sub_le _ _).trans (add_le_add (hb n) le_rfl)
  let D : Set H := range fun A : M => (A : H →L[ℂ] H) Ω
  have hDense : Dense D := hc
  have hZero (x : H) : Tendsto (fun n => inner ℂ x (Δ n)) atTop (𝓝 0) := by
    apply Lower.Far.tendsto_zero_of_dense (f := fun n x => inner ℂ x (Δ n)) hDense
      (show 0 ≤ 1 + ‖v‖ from add_nonneg zero_le_one (norm_nonneg _)) ?_ ?_ x
    · intro n x y
      rw [← inner_sub_left, mul_comm (1 + ‖v‖)]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hΔ n) (norm_nonneg _))
    · rintro _ ⟨A, rfl⟩
      simpa only [Δ, inner_sub_right, sub_self] using
        (h A A.property).sub (tendsto_const_nhds (x := inner ℂ ((A : H →L[ℂ] H) Ω) v))
  let K := j.toLinearMap.range
  have hClosed : IsClosed (K : Set H) := j.isometry.isClosedEmbedding.isClosed_range
  have hDouble : Kᗮᗮ = K :=
    K.orthogonal_orthogonal_eq_closure.trans hClosed.submodule_topologicalClosure_eq
  change v ∈ K
  rw [← hDouble]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro x hx
  have hcx (n : ℕ) : inner ℂ x (c n) = 0 :=
    (Submodule.mem_orthogonal' K x).mp hx _ (hm n)
  have hLim : Tendsto (fun n => inner ℂ x (c n)) atTop (𝓝 (inner ℂ x v)) := by
    simpa only [Δ, inner_sub_right, sub_add_cancel, zero_add] using
      (hZero x).add (tendsto_const_nhds (x := inner ℂ x v))
  exact tendsto_nhds_unique hLim (by simpa only [hcx] using (tendsto_const_nhds (x := (0 : ℂ))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin
end
