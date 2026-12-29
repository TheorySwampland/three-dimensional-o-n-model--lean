module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Free.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Volume
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith

/-! A record for finite marginals of the free state persists through
the joint low-digit limit and then in the actual free boxes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail

open Filter Matrix MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open UniqueCFT.Entropy.Mutual
open NonGaussian (betaChi)

private theorem exhaust_free :
    Tendsto (fun i : ℕ × ℕ => Plane.block i.2 (Plane.layer i.1))
      ((atTop : Filter ℕ).curry atTop) atTop := by
  refine tendsto_atTop.mpr fun F => eventually_curry_iff.mpr ?_
  filter_upwards [Plane.Limit.eventually_layer (F.image Prod.fst)] with n hn
  change ∀ᶠ m : ℕ in atTop, ∀ i ∈ F, i ∈ Plane.block m (Plane.layer n)
  refine (eventually_all_finset F).mpr fun i hi => ?_
  exact (eventually_gt_atTop i.2).mono fun _ hm =>
    Plane.mem_block.mpr ⟨hn (Finset.mem_image_of_mem Prod.fst hi), hm⟩

private theorem close_reverse {A : Type} [Fintype A] [DecidableEq A] {d : ℝ}
    {M N : Matrix A A ℝ} (h : Close d M N) : Close d N M := by
  intro X
  have hX := h X
  simp only [Matrix.sub_mul, trace_sub] at hX ⊢
  rwa [abs_sub_comm]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B P Q : Finset Sweep.Site}
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {δ ε : ℝ}

theorem via_free (hν : IsFreeBoundaryState betaChi ν)
    (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (h : ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      let μ := Plane.data ν
      let D := Plane.block m (Plane.layer n)
      Via I J δ (finiteJoint μ D (Plane.block_disjoint m (hd.mono ha hb)))
        (finiteJoint μ D (Plane.block_disjoint m hd))) :
    ∀ᶠ k : ℕ in atTop,
      Via I J (δ + ε) (localJoint (Plane.data ν) (Plane.block_disjoint k (hd.mono ha hb)))
        (localJoint (Plane.data ν) (Plane.block_disjoint k hd)) := by
  let η := ε / 3
  have hη : 0 < η := div_pos hε (by norm_num)
  filter_upwards [(sampled_error_tendsto P Q).eventually_lt_const hη] with k htail
  let μ := Plane.data ν
  have hv₁ := eventually_curry_iff.mp (Label.Volume.eventually_close_of_tendsto
    ((Label.Plane.tendsto_joint μ (Plane.block_disjoint k (hd.mono ha hb))).comp exhaust_free) hη)
  have hv₂ := eventually_curry_iff.mp (Label.Volume.eventually_close_of_tendsto
    ((Label.Plane.tendsto_joint μ (Plane.block_disjoint k hd)).comp exhaust_free) hη)
  obtain ⟨n, hn, hn₁, hn₂, hPQ⟩ :=
    (h.and (hv₁.and (hv₂.and (Plane.Limit.eventually_layer (P ∪ Q))))).exists
  obtain ⟨m, hm, ht, hs, hkm⟩ :=
    (hn.and (hn₁.and (hn₂.and (eventually_ge_atTop k)))).exists
  let D := Plane.block m (Plane.layer n)
  have hP : P ⊆ Plane.layer n := Finset.subset_union_left.trans hPQ
  have hQ : Q ⊆ Plane.layer n := Finset.subset_union_right.trans hPQ
  have ha' := Plane.block_mono hkm (Finset.Subset.refl A)
  have hb' := Plane.block_mono hkm (Finset.Subset.refl B)
  have hp' := Plane.block_mono hkm (Finset.Subset.refl P)
  have hq' := Plane.block_mono hkm (Finset.Subset.refl Q)
  have hD : Plane.block m P ∪ Plane.block m Q ⊆ D :=
    Finset.union_subset (Plane.block_mono le_rfl hP) (Plane.block_mono le_rfl hQ)
  have hD' : Plane.block m A ∪ Plane.block m B ⊆ D :=
    Finset.union_subset (Plane.block_mono le_rfl (ha.trans hP)) (Plane.block_mono le_rfl (hb.trans hQ))
  let d := 2 * (Plane.Tail.quota betaChi P k + Plane.Tail.quota betaChi Q k)
  have hd₀ : 0 ≤ d := mul_nonneg zero_le_two
    (add_nonneg (Plane.Tail.quota_nonneg _ _ _) (Plane.Tail.quota_nonneg _ _ _))
  have h₁ := hm.input hd₀ (free hν P Q hd hkm hD)
  have h₂ := (h₁.pre (attachPattern hp') (attachPattern hq')).input hη.le hs
  have h₃ := h₂.post (add_nonneg (add_nonneg hδ hd₀) hη.le) (discardPattern ha') (discardPattern hb')
  rw [discard_pattern_pair μ ha' hb' (Plane.block_disjoint m (hd.mono ha hb)) hD'] at h₃
  change d < η at htail
  exact (h₃.output (close_reverse ht)).mono (by linarith only [htail, show η = ε / 3 from rfl])

theorem via_sampled_of_free (hν : IsFreeBoundaryState betaChi ν)
    (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (h : ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      let μ := Plane.data ν
      let D := Plane.block m (Plane.layer n)
      Via I J δ (finiteJoint μ D (Plane.block_disjoint m (hd.mono ha hb)))
        (finiteJoint μ D (Plane.block_disjoint m hd))) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      let μ := Plane.data (Plane.sample n)
      let D := Plane.block m (Plane.layer n)
      Via I J (δ + ε) (finiteJoint μ D (Plane.block_disjoint m (hd.mono ha hb)))
        (finiteJoint μ D (Plane.block_disjoint m hd)) := by
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  obtain ⟨_,hk,hs⟩ := ((via_free hν ha hb hd hδ hη h).and (via_sampled hν ha hb hd hη)).exists
  have he := hs I J (δ + η) (add_nonneg hδ hη.le) hk
  simpa only [show δ + η + η = δ + ε by dsimp [η]; linarith] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail
end
