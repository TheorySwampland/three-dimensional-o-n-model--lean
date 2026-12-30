module

public import UniqueCFT.Entropy.Contact.Seam

/-! A compact portion of an interface can be covered by open disks
whose outer boundary may be removed from any bounded open window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Partition

open Metric Set
open UniqueCFT.Entropy.Sweep (CircleCover PlanarLocal)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}
    {K W O D E F G I J A B : Set ℂ}

def RemovableRim (M : Set ℂ → VonNeumannAlgebra H) (O : Set ℂ) : Prop :=
  ∀ A : Set ℂ, IsOpen A → Bornology.IsBounded A → M A ≤ M (O ∪ (A \ closure O))

private theorem add_disk (hm : Monotone M) {r : ℝ} (hc : CircleCover M r)
    (h : RemovableRim M O) (z : ℂ) : RemovableRim M (ball z r ∪ O) := by
  intro A ha hb
  let B := A \ closedBall z r
  have ho : IsOpen B := ha.sdiff isClosed_closedBall
  refine hc A ha hb z _ fun y hy => ?_
  have hn : dist y z ≠ r := hy.2
  rcases lt_or_gt_of_ne hn with hl|hl
  · obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp (ha.inter isOpen_ball) y
      ⟨hy.1,mem_ball.mpr hl⟩
    exact ⟨d,hd,hs.trans inter_subset_left,
      hm ((hs.trans inter_subset_right).trans (subset_union_left.trans subset_union_left))⟩
  · have hy' : y ∈ B := ⟨hy.1,fun hy => hl.not_ge (mem_closedBall.mp hy)⟩
    obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp ho y hy'
    refine ⟨d,hd,hs.trans sdiff_subset,
      (hm hs).trans ((h B ho (hb.subset sdiff_subset)).trans (hm ?_))⟩
    rintro w (hw | ⟨hw,hv⟩)
    · exact Or.inl (Or.inr hw)
    refine Or.inr ⟨hw.1,?_⟩
    rw [closure_union]
    exact fun he => he.elim (fun he => hw.2 (closure_minimal ball_subset_closedBall
      isClosed_closedBall he)) hv

theorem rim_cover (hm : Monotone M) (hc : ∀ r, 0 < r → CircleCover M r)
    (hk : IsCompact K) (ho : IsOpen W) (hs : K ⊆ W) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ O ⊆ W ∧ RemovableRim M O := by
  classical
  choose r hr hh using fun z : K => Metric.isOpen_iff.mp ho z.val (hs z.property)
  let U (z : K) := ball z.val (r z)
  have hu (z : K) : IsOpen (U z) := isOpen_ball
  have ht : K ⊆ ⋃ z, U z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr _)⟩
  obtain ⟨s,hs'⟩ := hk.elim_finite_subcover U hu ht
  refine ⟨⋃ z ∈ s, U z,isOpen_biUnion fun z _ => hu z,hs',iUnion₂_subset fun z _ => hh z,?_⟩
  clear hs'
  induction s using Finset.induction_on with
  | empty => simp [RemovableRim]
  | @insert z s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact add_disk hm (hc _ (hr z)) ih z.val

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Partition
