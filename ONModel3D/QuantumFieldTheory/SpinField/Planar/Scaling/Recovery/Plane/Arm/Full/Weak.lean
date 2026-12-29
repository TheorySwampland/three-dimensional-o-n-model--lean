module

public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Ring

/-! A bounded family tested on a dense span has its weak limit in the
closure of any convex set that contains the family. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Full

open Filter
open scoped Topology

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {l : Filter I} {S : Set H} (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (c : I → H) {K : ℝ} (hb : ∀ i, ‖c i‖ ≤ K) {g : H}
    (h : ∀ s ∈ S, Tendsto (fun i => inner ℂ s (c i)) l (𝓝 (inner ℂ s g)))

include hS hb h in
theorem weak_dense (y : H) : Tendsto (fun i => inner ℂ y (c i)) l (𝓝 (inner ℂ y g)) := by
  have hspan : ∀ x ∈ Submodule.span ℂ S,
      Tendsto (fun i => inner ℂ x (c i)) l (𝓝 (inner ℂ x g)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simpa only [inner_zero_left] using tendsto_const_nhds
    | add x z _ _ hx hz => simpa only [inner_add_left] using hx.add hz
    | smul a x _ hx => simpa only [inner_smul_left] using hx.const_mul _
  have hd : Dense (Submodule.span ℂ S : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hS
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := |K| + ‖g‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨x, hx, hxS⟩ := Metric.dense_iff.mp hd y (ε / 2 / M) (by positivity)
  have hyx : ‖y - x‖ < ε / 2 / M := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.mem_ball.mp hx
  filter_upwards [Metric.tendsto_nhds.mp (hspan x hxS) (ε / 2) (half_pos hε)] with i hi
  rw [dist_eq_norm] at hi ⊢
  have he : inner ℂ y (c i) - inner ℂ y g =
      inner ℂ (y - x) (c i - g) + (inner ℂ x (c i) - inner ℂ x g) := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hc : ‖c i - g‖ ≤ M :=
    (norm_sub_le _ _).trans (by linarith only [hb i, le_abs_self K, show M = |K| + ‖g‖ + 1 from rfl])
  have hfirst : ‖inner ℂ (y - x) (c i - g)‖ ≤ ε / 2 :=
    (norm_inner_le_norm _ _).trans ((mul_le_mul hyx.le hc (norm_nonneg _) (by positivity)).trans_eq
      (div_mul_cancel₀ _ hM.ne'))
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith only [hfirst, hi])

include hS hb h in
theorem mem_closure_of_weak [CompleteSpace H] [l.NeBot] {C : Set H} (hC : Convex ℝ C)
    (hc : ∀ i, c i ∈ C) : g ∈ closure C := by
  by_contra hg
  obtain ⟨f, u, hu, hgu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    hC.closure isClosed_closure hg
  let y := (InnerProductSpace.toDual ℂ H).symm f
  have hf (x : H) : inner ℂ y x = f x := InnerProductSpace.toDual_symm_apply
  have hlim := (Complex.continuous_re.tendsto _).comp (weak_dense hS c hb h y)
  have hle : (inner ℂ y g).re ≤ u := by
    refine le_of_tendsto hlim (.of_forall fun i => ?_)
    change (inner ℂ y (c i)).re ≤ u
    rw [hf]
    exact (hu _ (subset_closure (hc i))).le
  rw [hf] at hle
  exact absurd hle (not_le.mpr hgu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Full
end
