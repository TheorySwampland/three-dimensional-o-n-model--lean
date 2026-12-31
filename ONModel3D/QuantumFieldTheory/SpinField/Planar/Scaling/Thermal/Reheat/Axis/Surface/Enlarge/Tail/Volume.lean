module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Label.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Tail.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Volume
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Volume
import Mathlib.Tactic.Linarith

/-! A fixed record comparison of low digits passes to all sufficiently
large thermal samples and then to all sufficiently fine readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Tail

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy UniqueCFT.Entropy.Mutual
open Equator.Contact.Outer.Channel (Close Via)
open Equator.Contact.Outer.Channel.Tail (attachPattern)
open scoped Topology
open Equator.Contact.Outer.Channel.Tail (close_reverse discardPattern discard_pattern_pair)

theorem via_sampled (β : Length.Band) {A B P Q : Finset Sweep.Site}
    (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (I J : Type) [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (δ : ℝ), 0 ≤ δ →
      Via I J δ (localJoint (Equator.Plane.data (XY.freeState β)) (Equator.Plane.block_disjoint k (hd.mono ha hb)))
        (localJoint (Equator.Plane.data (XY.freeState β)) (Equator.Plane.block_disjoint k hd)) →
      ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        let μ := Equator.Plane.data (Surface.sample β n)
        let D := Equator.Plane.block m (Equator.Plane.layer n)
        Via I J (δ + ε) (finiteJoint μ D (Equator.Plane.block_disjoint m (hd.mono ha hb)))
          (finiteJoint μ D (Equator.Plane.block_disjoint m hd)) := by
  let η := ε / 3
  have hη : 0 < η := div_pos hε (by norm_num)
  filter_upwards [(error_tendsto β A B).eventually_lt_const hη] with k htail
  intro I J _ _ _ _ δ hδ h
  have hv₁ := eventually_curry_iff.mp
    (Enlarge.Label.close β (Equator.Plane.block_disjoint k (hd.mono ha hb)) hη)
  have hv₂ := eventually_curry_iff.mp (Enlarge.Label.close β (Equator.Plane.block_disjoint k hd) hη)
  filter_upwards [hv₁, hv₂, Equator.Plane.Limit.eventually_layer (P ∪ Q)] with n h₁ h₂ hPQ
  filter_upwards [h₁, h₂, eventually_ge_atTop k] with m ht hs hkm
  let μ := Equator.Plane.data (Surface.sample β n)
  let D := Equator.Plane.block m (Equator.Plane.layer n)
  have hP : P ⊆ Equator.Plane.layer n := Finset.subset_union_left.trans hPQ
  have hQ : Q ⊆ Equator.Plane.layer n := Finset.subset_union_right.trans hPQ
  have ha' := Equator.Plane.block_mono hkm (Finset.Subset.refl A)
  have hb' := Equator.Plane.block_mono hkm (Finset.Subset.refl B)
  have hp' := Equator.Plane.block_mono hkm (Finset.Subset.refl P)
  have hq' := Equator.Plane.block_mono hkm (Finset.Subset.refl Q)
  have hD : Equator.Plane.block m P ∪ Equator.Plane.block m Q ⊆ D :=
    Finset.union_subset (Equator.Plane.block_mono le_rfl hP) (Equator.Plane.block_mono le_rfl hQ)
  have h₃ := (h.input hη.le (close_reverse hs)).post
    (add_nonneg hδ hη.le) (attachPattern ha') (attachPattern hb')
  rw [← discard_pattern_pair μ hp' hq' (Equator.Plane.block_disjoint m hd) hD] at h₃
  have h₄ := h₃.pre (discardPattern hp') (discardPattern hq')
  have h₅ := (sampled β A B (hd.mono ha hb) hkm (ha.trans hP) (hb.trans hQ)).trans
    (ht.map hη.le ((attachPattern ha').tensor (attachPattern hb')))
  exact (h₄.output h₅).mono (by linarith only [htail, show η = ε / 3 from rfl])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Tail
end
