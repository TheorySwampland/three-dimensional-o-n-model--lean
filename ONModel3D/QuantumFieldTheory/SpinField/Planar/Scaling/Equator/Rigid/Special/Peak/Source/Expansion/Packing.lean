module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Cut

/-! Treat the coefficient test as a bounded spectator outside
all the projected cores. A direct point or pair of points may
be included in the spectator at its absolute moment price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Equator.Quiet.Profile.Price (Hole Paid Packing Rate bundle)
open Critical NonGaussian

variable {ι : Type} {F : Frame} {f g : Point 2 → ℝ} {B M N C : ℝ}
    {T : Finset Site} {Y : Observable} {s : Finset ι} {q : ι → Hole}

theorem test (h : Segment F f g B M) (hC : Rate C)
    (hy : Direct F B T Y N)
    (ha : ∀ i ∈ s, Avoids F f g (q i))
    (hh : ∀ i ∈ s, Disjoint T (q i).guard)
    (hj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (q i).guard (q j).guard) :
    Test F f g (bundle q s Y) ((∏ i ∈ s, C * (q i).charge) * N * M) := by
  intro t ht b hb hb'
  have hf := h.positive t ht.le
  let G := s.biUnion fun i => (q i).guard
  obtain ⟨D,hD⟩ := F.covers_compact h.direction.compact
  let S := T ∪ (D \ G)
  let I := S ∪ G
  have hs : T ⊆ S := Finset.subset_union_left
  have hg : F.CoversField g S := by
    intro x hx z hz
    refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hD x hx z hz,?_⟩)
    intro hw
    obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp hw
    exact hx (ha i hi z hi' x hz).2
  have hk : Packing I S q s := by
    refine ⟨Finset.subset_union_left,fun i hi z hz =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hz⟩),?_,hj⟩
    intro i hi
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    rcases Finset.mem_union.mp hz with he | he
    · exact Finset.disjoint_left.mp (hh i hi) he hz'
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_biUnion.mpr ⟨i,hi,hz'⟩)
  have hw : ∀ z ∈ I, z ∉ S → F.site (affine f g t) z = 0 := by
    intro z hz hn
    obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hz).resolve_left hn)
    exact (ha i hi).zero h.smooth t z hi'
  let W := Y * (b ∘ F.field g)
  have hW : IsBoundedObservable W :=
    hy.bounded.mul (.of_continuous (hb.comp (Cloud.field_continuous h.smooth h.direction)))
  have he : DependsOn W (S : Set Site) := fun _ _ e =>
    congrArg₂ (· * ·) ((hy.mono hs).support e)
      (congrArg b (hg.field_support h.smooth h.direction e))
  rw [show bundle q s Y * (b ∘ F.field g) = bundle q s W by
    funext σ; simp only [bundle,W,Pi.mul_apply,mul_assoc]]
  refine raw_bound h ht.le (hk.paid hC (Frame.site_nonneg h.smooth hf.nonneg) hw hW he ?_)
  intro U hU
  have hu : Packing U S q s :=
    ⟨hk.inside.trans hU,fun i hi => (hk.room i hi).trans hU,hk.clear,hk.apart⟩
  refine (Equator.Quiet.Profile.Price.mean_mono _ _ hW.abs hy.bounded.abs ?_).trans
    (hy.bound hf _ (hs.trans hu.subset))
  intro σ
  change |Y σ * b (F.field g σ)| ≤ |Y σ|
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb' _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
