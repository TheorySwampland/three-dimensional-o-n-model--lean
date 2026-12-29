module

public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Compactness.SigmaCompact

/-! Cutting a locally continuous weight off inside an open set controls
both its value and the discarded part by the original absolute value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter
namespace Response

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] {U : Set X} {w : X → ℝ}

theorem cutoff (hU : IsOpen U) :
    ∃ u : ℕ → C(X,ℝ), (∀ n, IsCompact (tsupport (u n))) ∧
    (∀ n, tsupport (u n) ⊆ U) ∧ (∀ n x, u n x ∈ Set.Icc 0 1) ∧
    ∀ x ∈ U, ∀ᶠ n in atTop, u n x = 1 := by
  let : LocallyCompactSpace ↥U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let K (n : ℕ) := Subtype.val '' compactCovering ↥U n
  have hk (n) : IsCompact (K n) := (isCompact_compactCovering _ n).image continuous_subtypeVal
  have hu (n) : K n ⊆ U := Set.image_subset_iff.mpr fun x _ => x.property
  choose u h₁ h₂ h₃ h₄ using fun n =>
    exists_continuousMap_one_of_isCompact_subset_isOpen (hk n) hU (hu n)
  refine ⟨u,h₂,h₃,h₄,fun x hx => ?_⟩
  obtain ⟨m,hm⟩ := exists_mem_compactCovering (⟨x,hx⟩ : ↥U)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact h₁ n (show x ∈ K n from
    ⟨⟨x,hx⟩,compactCovering_subset _ hn hm,rfl⟩)

theorem cutoff_weight (hU : IsOpen U) (hw : ContinuousOn w U) :
    ∃ v : ℕ → X → ℝ,
      (∀ n, Continuous (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ U) ∧
      (∀ n x, |v n x| ≤ |w x| ∧ |w x - v n x| ≤ |w x|) ∧
      ∀ x, (x ∈ U ∨ w x = 0) → ∀ᶠ n in atTop, v n x = w x := by
  obtain ⟨u,hc,hs,hb,h⟩ := cutoff hU
  refine ⟨fun n x => u n x * w x,?_,?_,?_⟩
  · intro n
    have ht : tsupport (fun x => u n x * w x) ⊆ tsupport (u n) :=
      tsupport_mul_subset_left
    exact ⟨((u n).continuous.continuousOn.mul hw).continuous_of_tsupport_subset hU
      (ht.trans (hs n)),(hc n).of_isClosed_subset (isClosed_tsupport _) ht,ht.trans (hs n)⟩
  · intro n x
    obtain ⟨hl,hr⟩ := hb n x
    rw [abs_mul,abs_of_nonneg hl,← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr)]
    exact ⟨mul_le_of_le_one_left (abs_nonneg _) hr,
      mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hl)⟩
  intro x hx
  rcases hx with hx|hx
  · filter_upwards [h x hx] with n hn
    rw [hn,one_mul]
  exact Eventually.of_forall fun _ => by simp only [hx,mul_zero]

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
