module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Mesh
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! A fixed record size that occurs frequently along every admissible
sequence occurs eventually along the given ultrafilter for some size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy UniqueCFT.Entropy.Mutual
open Loop.Time.Light
open NonGaussian (betaChi)

private theorem eventually_of_sequences {α K : Type*} [Countable K] {L : Filter α}
    [L.IsCountablyGenerated] {U : Ultrafilter α} (hL : (U : Filter α) ≤ L)
    {R : K → α → Prop}
    (h : ∀ s : ℕ → α, Tendsto s atTop L → ∃ k, ∃ᶠ n in atTop, R k (s n)) :
    ∃ k, ∀ᶠ i in U, R k i := by
  by_contra hn
  let B (k : K) : Filter α := 𝓟 {i | ¬ R k i}
  let F := L ⊓ ⨅ k, B k
  have hU : (U : Filter α) ≤ F := by
    refine le_inf hL (le_iInf fun k => le_principal_iff.mpr ?_)
    exact Ultrafilter.eventually_not.mpr (fun hk => hn ⟨k,hk⟩)
  let _ : F.NeBot := neBot_of_le hU
  obtain ⟨s,hs⟩ := F.exists_seq_tendsto
  obtain ⟨k,hk⟩ := h s (hs.mono_right inf_le_left)
  have hnR : ∀ᶠ n in atTop, ¬ R k (s n) :=
    tendsto_principal.mp (hs.mono_right (inf_le_right.trans (iInf_le B k)))
  obtain ⟨_,hr,hnr⟩ := (hk.and_eventually hnR).exists
  exact hnr hr

/-- Apply the fixed-size mesh lift when each sequence following the
shared countably generated filter admits a fixed-size comparison
frequently. The comparison size may depend on the sequence and accuracy. -/
theorem lift_select {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hV : (V : Filter Index) ≤ mesh U) {L : Filter ℕ} [L.IsCountablyGenerated]
    (hL : (U : Filter ℕ) ≤ L) {A B P Q : ℕ → Finset Sweep.Site}
    (h : ∀ s : ℕ → ℕ, Tendsto s atTop L → ∀ δ : ℝ, 0 < δ → ∃ a b : ℕ, ∃ᶠ j in atTop,
      ∃ ha : A (s j) ⊆ P (s j), ∃ hb : B (s j) ⊆ Q (s j), ∃ hd : Disjoint (P (s j)) (Q (s j)),
      ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        let μ := Plane.data ν
        let D := Plane.block m (Plane.layer n)
        Via (Fin a) (Fin b) δ (finiteJoint μ D (Plane.block_disjoint m (hd.mono ha hb)))
          (finiteJoint μ D (Plane.block_disjoint m hd))) :
    Lift (V : Filter Index) ((fixed A).joint (fixed B)) ((fixed P).joint (fixed Q)) := by
  refine lift_mesh hν hV fun δ hδ => ?_
  let R (d : ℕ × ℕ) (i : ℕ) :=
    ∃ ha : A i ⊆ P i, ∃ hb : B i ⊆ Q i, ∃ hd : Disjoint (P i) (Q i),
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      let μ := Plane.data ν
      let D := Plane.block m (Plane.layer n)
      Via (Fin d.1) (Fin d.2) δ (finiteJoint μ D (Plane.block_disjoint m (hd.mono ha hb)))
        (finiteJoint μ D (Plane.block_disjoint m hd))
  have hs : ∀ s : ℕ → ℕ, Tendsto s atTop L → ∃ d, ∃ᶠ j in atTop, R d (s j) := by
    intro s ht
    obtain ⟨a,b,hab⟩ := h s ht δ hδ
    exact ⟨(a,b),hab⟩
  obtain ⟨⟨a,b⟩,hab⟩ := eventually_of_sequences hL hs
  exact ⟨a,b,hab⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail
end
