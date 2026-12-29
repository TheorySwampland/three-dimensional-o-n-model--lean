module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Via
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Volume
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith

/-! A common low-digit record compares the two actual finite-box states.
Only the target requires a high-digit approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail

open Filter Matrix MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open UniqueCFT.Entropy.Mutual
open NonGaussian (betaChi)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable {ι : Type} [DecidableEq ι] {s t S T D : Finset ι}

def discardPattern (hs : s ⊆ S) : Channel (Pattern S) (Pattern s) :=
  (discardRecord (Pattern s) (Pattern (S \ s))).comp (ofEquiv (subsetSplit hs))

theorem discard_pattern_pair (μ : ProbabilityMeasure (ι → Bool))
    (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T) (hD : S ∪ T ⊆ D) :
    ((discardPattern hs).tensor (discardPattern ht)).map (finiteJoint μ D hd) =
      finiteJoint μ D (hd.mono hs ht) := by
  rw [discardPattern, discardPattern, map_tensor_comp, ← Label.Plane.state_channel]
  exact Label.Plane.discard_state μ D hs ht hd hD

private theorem close_reverse {A : Type} [Fintype A] [DecidableEq A] {d : ℝ}
    {M N : Matrix A A ℝ} (h : Close d M N) : Close d N M := by
  intro X
  have hX := h X
  simp only [Matrix.sub_mul, trace_sub] at hX ⊢
  rwa [abs_sub_comm]

theorem via_sampled {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {A B P Q : Finset Sweep.Site}
    (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (I J : Type) [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (δ : ℝ), 0 ≤ δ →
      Via I J δ (localJoint (Plane.data ν) (Plane.block_disjoint k (hd.mono ha hb)))
        (localJoint (Plane.data ν) (Plane.block_disjoint k hd)) →
      ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        let μ := Plane.data (Plane.sample n)
        let D := Plane.block m (Plane.layer n)
        Via I J (δ + ε) (finiteJoint μ D (Plane.block_disjoint m (hd.mono ha hb)))
          (finiteJoint μ D (Plane.block_disjoint m hd)) := by
  let η := ε / 3
  have hη : 0 < η := div_pos hε (by norm_num)
  filter_upwards [(sampled_error_tendsto A B).eventually_lt_const hη] with k htail
  intro I J _ _ _ _ δ hδ h
  have hv₁ := eventually_curry_iff.mp
    (Label.Volume.close hν (Plane.block_disjoint k (hd.mono ha hb)) hη)
  have hv₂ := eventually_curry_iff.mp (Label.Volume.close hν (Plane.block_disjoint k hd) hη)
  filter_upwards [hv₁, hv₂, Plane.Limit.eventually_layer (P ∪ Q)] with n h₁ h₂ hPQ
  filter_upwards [h₁, h₂, eventually_ge_atTop k] with m ht hs hkm
  let μ := Plane.data (Plane.sample n)
  let D := Plane.block m (Plane.layer n)
  have hP : P ⊆ Plane.layer n := Finset.subset_union_left.trans hPQ
  have hQ : Q ⊆ Plane.layer n := Finset.subset_union_right.trans hPQ
  have ha' := Plane.block_mono hkm (Finset.Subset.refl A)
  have hb' := Plane.block_mono hkm (Finset.Subset.refl B)
  have hp' := Plane.block_mono hkm (Finset.Subset.refl P)
  have hq' := Plane.block_mono hkm (Finset.Subset.refl Q)
  have hD : Plane.block m P ∪ Plane.block m Q ⊆ D :=
    Finset.union_subset (Plane.block_mono le_rfl hP) (Plane.block_mono le_rfl hQ)
  have h₃ := (h.input hη.le (close_reverse hs)).post
    (add_nonneg hδ hη.le) (attachPattern ha') (attachPattern hb')
  rw [← discard_pattern_pair μ hp' hq' (Plane.block_disjoint m hd) hD] at h₃
  have h₄ := h₃.pre (discardPattern hp') (discardPattern hq')
  have h₅ := (sampled A B (hd.mono ha hb) hkm (ha.trans hP) (hb.trans hQ)).trans
    (ht.map hη.le ((attachPattern ha').tensor (attachPattern hb')))
  exact (h₄.output h₅).mono (by linarith only [htail, show η = ε / 3 from rfl])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail
end
