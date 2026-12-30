module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Round.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Round.Area
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Bound the two conditional information terms for a disk and its sloping outer shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Round

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy.Sweep
open Equator.Prior
open Equator.Prior.Square (below below_place place_height coordinate_norm cmi_swap flat_union
  flat_box flat_disjoint)
open Equator.Plane (place layer)
open Equator.Loop.Time.Bound.Round.Frame (v_place)

variable {β : ℝ} (F : Equator.Loop.Time.Bound.Round.Frame) {n : ℕ} {C K d : ℝ} {Z A B : Finset UniqueCFT.Entropy.Sweep.Site}

private theorem disk_flat_mem {S : Finset UniqueCFT.Entropy.Sweep.Site} {p : QFTModel.ONModel3D.Site}
    (h : p ∈ flat S) : ∃ a ∈ S, place a = p := Finset.mem_image.mp h

/-- Information between two planar sets with a uniform gap. -/
theorem planar (hd : 192 < d) (hC : 0 ≤ C) (hB : Surface.Square.Blocked β n C) (hn : F.extent (18 * (F.size + d)) ≤ n)
    (hz : Z ⊆ layer n) (ha : A ⊆ layer n) (hb : B ⊆ layer n) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hab : Disjoint A B) (r : UniqueCFT.Entropy.Sweep.Site → ℝ) (low : ∀ i ∈ A, d ≤ r i)
    (high : ∀ i ∈ A, r i ≤ 2 * (F.size + d)) (near : ∀ i ∈ A, |F.u i| ≤ r i)
    (far : ∀ i ∈ A, ∀ j ∈ B, r i ≤ F.u j - F.u i) :
    Equator.Prior.cmi (Surface.sample β n) (flat Z) (flat A) (flat B) ≤ 5 * 1028 ^ 2 * C * (1 + F.size / d) := by
  refine cost F hd hC hB hn (flat_box hz) (flat_box ha) (flat_box hb) (F.covered d ?_)
    (flat_disjoint hza.symm) (flat_disjoint hzb.symm) (flat_disjoint hab) (fun p => r (below p))
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [← flat_union] at hp
    obtain ⟨a, _, rfl⟩ := disk_flat_mem hp
    exact Or.inl rfl
  · intro p hp
    obtain ⟨a, h, rfl⟩ := disk_flat_mem hp
    simpa using low a h
  · intro p hp
    obtain ⟨a, h, rfl⟩ := disk_flat_mem hp
    simpa using high a h
  · intro p hp
    obtain ⟨a, h, rfl⟩ := disk_flat_mem hp
    simpa using near a h
  · intro p hp
    obtain ⟨a, h, rfl⟩ := disk_flat_mem hp
    simpa using (abs_nonneg _).trans (near a h)
  · intro p hp q hq
    obtain ⟨a, h, rfl⟩ := disk_flat_mem hp
    obtain ⟨b, h', rfl⟩ := disk_flat_mem hq
    have h₁ := (abs_le.mp (F.v_lipschitz (place a) (place b))).1
    rw [v_place, v_place] at h₁
    rw [below_place]
    linarith [far a h b h', norm_nonneg (place a - place b)]
  · intro p hp q hq
    obtain ⟨a, _, rfl⟩ := disk_flat_mem hp
    obtain ⟨b, _, rfl⟩ := disk_flat_mem hq
    rw [place_height, place_height, sub_self, abs_zero]
    exact add_nonneg (norm_nonneg _) zero_le_two

/-- Information between the leaning shell and all unread planar sites. -/
theorem upper (hd : 192 < d) (hC : 0 ≤ C) (hB : Surface.Square.Blocked β n C) (hn : F.extent (18 * (F.size + d)) ≤ n)
    (hz : Z ⊆ layer n) (ha : A ⊆ layer n) (hb : B ⊆ layer n) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hA : ∀ i ∈ A, F.u i ≤ 0) (hB' : ∀ i ∈ B, d < F.u i) :
    Equator.Prior.cmi (Surface.sample β n) (flat Z) (flat A ∪ flat B) (F.shell n d) ≤
      5 * 1028 ^ 2 * C * (1 + F.size / d) := by
  have hs := F.size_nonneg
  have time (S : Finset UniqueCFT.Entropy.Sweep.Site) : Disjoint (F.shell n d) (flat S) := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨a, _, rfl⟩ := disk_flat_mem hq
    have h := (F.mem_shell.mp hp).2.1
    rw [place_height] at h
    exact absurd h (by norm_num)
  have split (p : QFTModel.ONModel3D.Site) (hp : p ∈ F.shell n d) : (1:ℝ) ≤ p 0 ∧
      -1 ≤ (p 0 : ℝ) + F.v p - d / 2 ∧ (p 0 : ℝ) + F.v p - d / 2 ≤ 1 := by
    obtain ⟨_, h₁, h₂⟩ := F.mem_shell.mp hp
    exact ⟨by exact_mod_cast h₁, abs_le.mp h₂⟩
  rw [cmi_swap]
  refine cost F hd hC hB hn (flat_box hz) (fun p hp => (F.mem_shell.mp hp).1)
    (Finset.union_subset (flat_box ha) (flat_box hb)) (F.covered d ?_) (time Z) ?_ ?_
    (fun p => d + p 0) ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨a, _, rfl⟩ := disk_flat_mem hp
      exact Or.inl rfl
    · exact Or.inr (F.mem_shell.mp hp).2.2
  · exact Finset.disjoint_union_left.mpr ⟨flat_disjoint hza.symm, flat_disjoint hzb.symm⟩
  · exact Finset.disjoint_union_right.mpr ⟨time A, time B⟩
  · intro p hp
    linarith [(split p hp).1]
  · intro p hp
    linarith [(split p hp).2.2, F.depth p]
  · intro p hp
    obtain ⟨h₁, h₂, h₃⟩ := split p hp
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro p hp
    have h₁ := (split p hp).1
    rw [abs_of_nonneg (by linarith)]
    linarith
  · intro p hp q hq
    obtain ⟨h₁, h₂, h₃⟩ := split p hp
    have h₄ := coordinate_norm (p - q) 0
    have h₅ := abs_le.mp (F.v_lipschitz p q)
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨a, h, rfl⟩ := disk_flat_mem hq
      have h₆ := hA a h
      rw [v_place] at h₅
      rw [Pi.sub_apply, place_height, sub_zero] at h₄
      have h₇ := (le_abs_self _).trans h₄
      linarith [h₅.2]
    · obtain ⟨b, h, rfl⟩ := disk_flat_mem hq
      have h₆ := hB' b h
      rw [v_place] at h₅
      linarith [h₅.1]
  · intro p hp q hq
    obtain ⟨h₁, h₂, h₃⟩ := split p hp
    obtain ⟨k₁, k₂, k₃⟩ := split q hq
    have h₄ := abs_le.mp (F.v_sub p q)
    exact abs_le.mpr ⟨by linarith [h₄.1, h₄.2], by linarith [h₄.1, h₄.2]⟩

/-- Averaged entropy of the inside of a disk across a read gap. -/
theorem area (hd : 192 < d) (hC : 0 ≤ C) (hB : Surface.Square.Blocked β n C) (hK : 0 ≤ K)
    (hA : ∀ Z A B : Finset UniqueCFT.Entropy.Sweep.Site, ∀ T, Equator.Prior.Cut n Z A B T →
      Surface.record β n Z A ≤ K * (1 + Equator.Prior.cmi (Surface.sample β n) (flat Z) (flat A) (flat B) +
        Equator.Prior.cmi (Surface.sample β n) (flat Z) (flat A ∪ flat B) T))
    (hn : F.extent (18 * (F.size + d)) ≤ n) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hab : Disjoint A B) (hu : Z ∪ A ∪ B = layer n)
    (ha : ∀ i ∈ A, F.u i ≤ 0) (hb : ∀ i ∈ B, d < F.u i) :
    Surface.record β n Z A ≤ K * (1 + 2 * (5 * 1028 ^ 2 * C)) * (1 + F.size / d) := by
  have hz' : Z ⊆ layer n := hu ▸ Finset.subset_union_left.trans Finset.subset_union_left
  have ha' : A ⊆ layer n := hu ▸ Finset.subset_union_right.trans Finset.subset_union_left
  have hb' : B ⊆ layer n := hu ▸ Finset.subset_union_right
  have hs : 0 ≤ F.size / d := div_nonneg F.size_nonneg (by linarith)
  have hdep (i : UniqueCFT.Entropy.Sweep.Site) : -F.size ≤ 2 * F.u i := by
    simpa using F.depth (place i)
  have h₁ := planar F hd hC hB hn hz' ha' hb' hza hzb hab (fun i => d - F.u i)
    (fun i hi => by linarith [ha i hi]) (fun i hi => by linarith [hdep i, F.size_nonneg])
    (fun i hi => by rw [abs_of_nonpos (ha i hi)]; linarith)
    (fun i hi j hj => by linarith [hb j hj])
  have h₂ := upper F hd hC hB hn hz' ha' hb' hza hzb ha hb
  refine (hA Z A B _ (F.cut (by linarith) hza hzb hab hu ha hb)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have h₃ : 0 ≤ 5 * 1028 ^ 2 * C := by linarith
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Round
end
