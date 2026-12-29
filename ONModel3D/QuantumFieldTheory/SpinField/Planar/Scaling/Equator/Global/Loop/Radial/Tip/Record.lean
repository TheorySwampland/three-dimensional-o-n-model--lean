module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Tip.Disk
import Mathlib.Tactic.Ring

/-! Measure collars before disks. Only the disks selected from the
fixed list need to be controlled. The unmeasured microscopic pieces
are charged to the original entropy on a fixed set of sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial.Tip

open Filter MeasureTheory Finset
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open UniqueCFT.Entropy.Half
open Window.Pulse
open scoped Topology

variable {V A B Z : Finset Sweep.Site} {F : Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {C : ℝ} {J : Finset Disk}

theorem record (h : Law V F) (ha : A ⊆ V) (hb : B ⊆ V) (hd : Disjoint A B)
    (hj : ∀ z ∈ J, Ready V F ω C z.1 z.2 ∧ Ready V F ω C z.1 (2*z.2))
    (hq : ∀ z ∈ J, ∀ i ∈ B, 4*z.2 ≤ ‖position ω i - z.1‖) :
    info F ∅ A B ≤ remaining F A B (records (position ω) V A J) + J.card * (3*C) := by
  let g := guard (position ω) V A
  let p := inside (position ω) A
  have hg (z : Disk) (_ : z ∈ J) : g z ⊆ V := (filter_subset _ _).trans sdiff_subset
  have hp (z : Disk) (_ : z ∈ J) : p z ⊆ A := filter_subset _ _
  have hs (z : Disk) (hz : z ∈ J) : Budget V F (g z) B C := by
    refine (hj z hz).2 _ _ (hg z hz) hb (fun _ hi => (mem_filter.mp hi).2) (fun i hi => ?_)
    linarith only [hq z hz i hi]
  have ht (z : Disk) (hz : z ∈ J) : Budget V F (p z) (V \ (g z ∪ A)) C := by
    refine (hj z hz).1 _ _ ((hp z hz).trans ha) sdiff_subset
      (fun _ hi => (mem_filter.mp hi).2) (fun i hi => ?_)
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have hx : i ∉ A := fun hi => hn (mem_union_right _ hi)
    by_contra! hy
    exact hn (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,hx⟩,hy.le⟩))
  have hx := h.guards (empty_subset _) ha hb J g hg
    (fun _ _ => disjoint_sdiff_self_left.mono_left (filter_subset _ _)) hs
  have hy := h.cuts (biUnion_subset.mpr hg) ha hb hd J p hp
    (fun _ hz => subset_biUnion_of_mem g hz) ht
  rw [empty_union] at hx
  apply le_trans (show info F ∅ A B ≤ _ by simpa only [remaining,sdiff_empty] using hx)
  exact (add_le_add_left hy _).trans_eq (by unfold Half.records g p; ring)

theorem micro (h : Law V F) (ha : A ⊆ V) (hb : B ⊆ V) (hd : Disjoint A B) (hz : Z ⊆ V) :
    remaining F A B Z ≤ 2 * F ∅ (A \ Z) := by
  have hs := h.gain_nonneg (empty_subset _) (show Z ⊆ V \ ∅ by simpa using hz)
    (show A \ Z ⊆ V \ (∅ ∪ Z) by rw [empty_union]; exact sdiff_subset_sdiff_left Z ha)
  rw [empty_union] at hs
  exact (info_twice h hz (sdiff_subset_sdiff_left Z ha) (sdiff_subset_sdiff_left Z hb)
    (hd.mono sdiff_subset sdiff_subset)).trans
    (mul_le_mul_of_nonneg_left (sub_nonneg.mp hs) zero_le_two)

variable {S : Finset Sweep.Site → ℝ} {M : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}

theorem fixed (h : Tube.Box S U R) (hs : SiteBound S M) (A : Finset Sweep.Site) :
    ∀ᶠ n in atTop, ∀ E ⊆ A, R n ∅ E ≤ E.card * M + 1 := by
  have ht (E : Finset Sweep.Site) : S E ≤ E.card * M := by
    have he := hs.abs_union_sub_le E ∅
    rw [union_empty,h.empty,sub_zero] at he
    exact (le_abs_self _).trans he
  have hu : ∀ᶠ n in atTop, ∀ E ∈ A.powerset, R n ∅ E ≤ E.card * M + 1 :=
    (eventually_all_finset _).mpr fun E _ =>
      (h.read E).eventually_le_const ((ht E).trans_lt (lt_add_one _))
  exact hu.mono fun _ hh E hE => hh E (mem_powerset.mpr hE)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial.Tip
