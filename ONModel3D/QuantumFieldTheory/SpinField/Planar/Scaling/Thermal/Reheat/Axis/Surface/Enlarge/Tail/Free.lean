module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Tail.Volume
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Free
import Mathlib.Tactic.Linarith

/-! First compare the low digits of the thermal free row and then apply
the finite-volume comparison to the actual samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Tail

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy UniqueCFT.Entropy.Mutual
open Equator.Contact.Outer.Channel (Close Via)
open Equator.Contact.Outer.Channel.Tail (attachPattern)
open scoped Topology
open Equator.Contact.Outer.Channel.Tail (close_reverse discardPattern discard_pattern_pair)
open Equator.Contact.Outer.Channel.Tail (exhaust_free)

variable (β : Length.Band) {A B P Q : Finset Sweep.Site}
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {δ ε : ℝ}

theorem via_free
    (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (h : ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      let μ := Equator.Plane.data (XY.freeState β)
      let D := Equator.Plane.block m (Equator.Plane.layer n)
      Via I J δ (finiteJoint μ D (Equator.Plane.block_disjoint m (hd.mono ha hb)))
        (finiteJoint μ D (Equator.Plane.block_disjoint m hd))) :
    ∀ᶠ k : ℕ in atTop,
      Via I J (δ + ε) (localJoint (Equator.Plane.data (XY.freeState β)) (Equator.Plane.block_disjoint k (hd.mono ha hb)))
        (localJoint (Equator.Plane.data (XY.freeState β)) (Equator.Plane.block_disjoint k hd)) := by
  let η := ε / 3
  have hη : 0 < η := div_pos hε (by norm_num)
  filter_upwards [(error_tendsto β P Q).eventually_lt_const hη] with k htail
  let μ := Equator.Plane.data (XY.freeState β)
  have hv₁ := eventually_curry_iff.mp (Equator.Contact.Outer.Label.Volume.eventually_close_of_tendsto
    ((Equator.Contact.Outer.Label.Plane.tendsto_joint μ (Equator.Plane.block_disjoint k (hd.mono ha hb))).comp exhaust_free) hη)
  have hv₂ := eventually_curry_iff.mp (Equator.Contact.Outer.Label.Volume.eventually_close_of_tendsto
    ((Equator.Contact.Outer.Label.Plane.tendsto_joint μ (Equator.Plane.block_disjoint k hd)).comp exhaust_free) hη)
  obtain ⟨n, hn, hn₁, hn₂, hPQ⟩ :=
    (h.and (hv₁.and (hv₂.and (Equator.Plane.Limit.eventually_layer (P ∪ Q))))).exists
  obtain ⟨m, hm, ht, hs, hkm⟩ :=
    (hn.and (hn₁.and (hn₂.and (eventually_ge_atTop k)))).exists
  let D := Equator.Plane.block m (Equator.Plane.layer n)
  have hP : P ⊆ Equator.Plane.layer n := Finset.subset_union_left.trans hPQ
  have hQ : Q ⊆ Equator.Plane.layer n := Finset.subset_union_right.trans hPQ
  have ha' := Equator.Plane.block_mono hkm (Finset.Subset.refl A)
  have hb' := Equator.Plane.block_mono hkm (Finset.Subset.refl B)
  have hp' := Equator.Plane.block_mono hkm (Finset.Subset.refl P)
  have hq' := Equator.Plane.block_mono hkm (Finset.Subset.refl Q)
  have hD : Equator.Plane.block m P ∪ Equator.Plane.block m Q ⊆ D :=
    Finset.union_subset (Equator.Plane.block_mono le_rfl hP) (Equator.Plane.block_mono le_rfl hQ)
  have hD' : Equator.Plane.block m A ∪ Equator.Plane.block m B ⊆ D :=
    Finset.union_subset (Equator.Plane.block_mono le_rfl (ha.trans hP)) (Equator.Plane.block_mono le_rfl (hb.trans hQ))
  let d := 2 * (Equator.Plane.Tail.quota β P k + Equator.Plane.Tail.quota β Q k)
  have hd₀ : 0 ≤ d := mul_nonneg zero_le_two
    (add_nonneg (Equator.Plane.Tail.quota_nonneg _ _ _) (Equator.Plane.Tail.quota_nonneg _ _ _))
  have h₁ := hm.input hd₀ (restore β P Q hd hkm hD fun i _ =>
    Equator.Plane.Weight.free_pair (XY.freeState_free (Length.in_band β.property).1.le) i)
  have h₂ := (h₁.pre (attachPattern hp') (attachPattern hq')).input hη.le hs
  have h₃ := h₂.post (add_nonneg (add_nonneg hδ hd₀) hη.le) (discardPattern ha') (discardPattern hb')
  rw [discard_pattern_pair μ ha' hb' (Equator.Plane.block_disjoint m (hd.mono ha hb)) hD'] at h₃
  change d < η at htail
  exact (h₃.output (close_reverse ht)).mono (by linarith only [htail, show η = ε / 3 from rfl])

theorem via_sampled_of_free
    (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (h : ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      let μ := Equator.Plane.data (XY.freeState β)
      let D := Equator.Plane.block m (Equator.Plane.layer n)
      Via I J δ (finiteJoint μ D (Equator.Plane.block_disjoint m (hd.mono ha hb)))
        (finiteJoint μ D (Equator.Plane.block_disjoint m hd))) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      let μ := Equator.Plane.data (Surface.sample β n)
      let D := Equator.Plane.block m (Equator.Plane.layer n)
      Via I J (δ + ε) (finiteJoint μ D (Equator.Plane.block_disjoint m (hd.mono ha hb)))
        (finiteJoint μ D (Equator.Plane.block_disjoint m hd)) := by
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  obtain ⟨_,hk,hs⟩ := ((via_free β ha hb hd hδ hη h).and (via_sampled β ha hb hd hη)).exists
  have he := hs I J (δ + η) (add_nonneg hδ hη.le) hk
  simpa only [show δ + η + η = δ + ε by dsimp [η]; linarith] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Tail
end
