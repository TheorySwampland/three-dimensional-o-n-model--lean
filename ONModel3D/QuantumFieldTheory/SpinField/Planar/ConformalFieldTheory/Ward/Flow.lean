module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Flow.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Flow.Support

/-! A finite hyperbolic-time identity near zero gives the unit diamond
generator on the same Wightman word. Only compact windows in a single
neighborhood of the origin are used. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Filter Metric QFTInfra.Foundation
open scoped Topology

variable {n : ℕ} {Δ : ℝ} {w : Test 2 n →L[ℂ] ℂ}

/-- Local invariance of a given real-time word under finite diamond motions. -/
def PreservesFlow (Δ : ℝ) (w : Test 2 n →L[ℂ] ℂ) : Prop :=
  ∃ U ∈ 𝓝 (0 : Point 2), PreservesOn (flow Δ) w U

theorem PreservesFlow.unitDiamond (h : PreservesFlow Δ w) : UnitDiamond Δ w := by
  obtain ⟨U, hu, hp⟩ := h
  let V := U ∩ closedBall (0 : Point 2) (1/4)
  have hv : V ∈ 𝓝 (0 : Point 2) := inter_mem hu (closedBall_mem_nhds _ (by norm_num))
  have ht : FlowAt Δ (flow Δ) V :=
    fun f hf hs => flowAt Δ f hf (hs.trans Set.inter_subset_right)
  exact ht.unitDiamond hv fun f hf hs =>
    hp f hf (fun i => (hs i).trans Set.inter_subset_left)

/-- Even agreement along a set of nonzero times accumulating at zero is
enough, since the scalar derivative of each word already exists. -/
theorem unitDiamond_of_frequent {U : Set (Point 2)} (hu : U ∈ 𝓝 (0 : Point 2))
    (h : ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) →
      (∀ i, tsupport ⇑(f i) ⊆ U) → ∃ᶠ t in 𝓝[≠] (0 : ℝ),
        w (Rotation.productTest (flow Δ t ∘ f)) = w (Rotation.productTest f)) :
    UnitDiamond Δ w := by
  refine ⟨U ∩ closedBall (0 : Point 2) (1/4),
    inter_mem hu (closedBall_mem_nhds _ (by norm_num)), ?_⟩
  intro f hf hs g hg
  have hv (i) := (hs i).trans Set.inter_subset_right
  have hd := (flowAt Δ).derivative w hf hv hg
  have he : flow Δ 0 ∘ f = f := funext fun i => flow_zero Δ (hv i)
  have hz := h f hf (fun i => (hs i).trans Set.inter_subset_left)
  by_contra hn
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd).eventually_ne hn
  obtain ⟨t, ht', hne⟩ := (hz.and_eventually ht).exists
  simp only [zero_add, he, ht', sub_self, smul_zero, ne_eq, not_true_eq_false] at hne

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
