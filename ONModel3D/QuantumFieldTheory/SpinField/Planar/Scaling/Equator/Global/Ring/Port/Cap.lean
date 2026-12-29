module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Port.Definition

/-! Simultaneous ports in one finite volume. Each buffer avoids every
record, including all records from other components of the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Belt

open Filter Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Rim

variable {ι : Type} [Fintype ι] {q s R : ℝ} {A C T : Set ℂ}
    (b : Belt ι q s R A C T) (ω : Circle × ℂ)

def record : Finset Sweep.Site := Finset.univ.biUnion (b.tip ω)

theorem tip_le (i : ι) : b.tip ω i ⊆ b.record ω :=
  fun _ hz => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩

theorem record_subset : b.record ω ⊆ sites ω C \ sites ω b.W := by
  intro z hz
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
  exact b.tip_subset ω i hi

open scoped Classical in
def remote (ω : Circle × ℂ) (T : Set ℂ) (n : ℕ) : Finset Sweep.Site :=
  (Plane.layer n).filter (fun i => position ω i ∈ T)

theorem mem_remote {n : ℕ} {i : Sweep.Site} :
    i ∈ remote ω T n ↔ i ∈ Plane.layer n ∧ position ω i ∈ T := by
  classical
  exact Finset.mem_filter

theorem cap (hs : 0 < s) (hu : q ≤ 1/8000)
    (ha : Sweep.Window A) (hc : Sweep.Window C) :
    ∀ᶠ n in atTop, ∀ i, Rim.Cut.Cap (Plane.layer n) (sites ω A) (sites ω C) (remote ω T n)
      (b.tip ω i) (b.record ω \ b.tip ω i) (sites ω ((b.port i).lip q))
      (sites ω ((b.port i).high q)) (sites ω (b.port i).low) := by
  refine eventually_all.mpr fun i => ?_
  let u := b.port i
  have hp := u.window_lip q
  have hh := u.window_high q
  have hb := u.window_low
  have haa := sites_disjoint ha ((hp.union hh).union hb) (u.clear hs hu) ω
  rw [sites_union (hp.union hh).bounded hb.bounded,sites_union hp.bounded hh.bounded] at haa
  have hlow (n) : Disjoint (sites ω C ∪ remote ω T n) (sites ω u.low) := by
    refine Finset.disjoint_left.mpr fun j hj hy => disjoint_left.mp (u.lower hs)
      ?_ ((mem_sites hb.bounded).mp hy)
    exact (Finset.mem_union.mp hj).imp (mem_sites hc.bounded).mp
      (fun h => ((mem_remote ω).mp h).2)
  have hkeep := sites_disjoint hp hh (Rim.Chart.lip_high ..) ω
  have hrec : Disjoint (sites ω (u.high q)) (b.record ω) := by
    refine Finset.disjoint_left.mpr fun z hz hy => ?_
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hy
    by_cases hi : i = j
    · subst j
      exact Finset.disjoint_left.mp hkeep (Finset.mem_inter.mp hj).2 hz
    have hclean : Disjoint (u.high q) ((b.port j).lip q) :=
      (u.apart (b.port j) hs hu (b.span hi)).mono
        (subset_union_right.trans subset_union_left) (subset_union_left.trans subset_union_left)
    exact Finset.disjoint_left.mp (sites_disjoint hh ((b.port j).window_lip q) hclean ω)
      hz (Finset.mem_inter.mp hj).2
  filter_upwards [Plane.Limit.eventually_layer
    (sites ω (u.lip q) ∪ sites ω (u.high q) ∪ sites ω u.low)] with n hn
  refine ⟨hn,hkeep,sites_disjoint hp hb (Rim.Chart.lip_low ..) ω,
    sites_disjoint hh hb (Rim.Chart.high_low ..) ω,haa,Finset.inter_subset_right,hlow n,?_⟩
  rw [Finset.union_sdiff_of_subset (b.tip_le ω i)]
  exact Finset.subset_sdiff.mpr ⟨sites_mono hc.bounded (u.upper hs hu) ω,hrec⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Belt
end
