module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Port.Cap
import Mathlib.Tactic.Linarith

/-! Pointwise separation on a common lattice placement. A site in the
remaining condition near a tip belongs to the measured record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Belt

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Rim

variable {ι : Type} [Fintype ι] {q s R : ℝ} {A C T : Set ℂ}
    (b : Belt ι q s R A C T) (ω : Circle × ℂ)

omit [Fintype ι] in
theorem mem_core {i : Sweep.Site} : i ∈ b.core ω ↔ i ∈ sites ω b.W ∧
    ∃ j, ‖position ω i - (b.port j).p‖ < gap q s := by
  classical
  exact Finset.mem_filter

omit [Fintype ι] in
theorem core_subset : b.core ω ⊆ sites ω b.W :=
  fun _ hi => ((b.mem_core ω).mp hi).1

omit [Fintype ι] in
theorem away (hc : Sweep.Window C) (n : ℕ) :
    ∀ i ∈ sites ω b.W \ b.core ω, ∀ j ∈ Plane.layer n \ (remote ω T n ∪ sites ω C),
      gap q s/1000 ≤ ‖position ω i-position ω j‖ := by
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hj₀,hj'⟩ := Finset.mem_sdiff.mp hj
  refine b.far _ ((mem_sites (hc.bounded.subset b.hW)).mp hi) ?_ _ ?_
  · exact fun u => le_of_not_gt fun h =>
      hi' ((b.mem_core ω).mpr ⟨hi,u,h⟩)
  · exact fun hy => hj' (Finset.mem_union.mpr
      (hy.imp (fun h => (mem_remote ω).mpr ⟨hj₀,h⟩) (mem_sites hc.bounded).mpr))

theorem outside (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1/8000)
    (ha : Sweep.Window A) (hc : Sweep.Window C) (n : ℕ) :
    ∀ i ∈ b.core ω, ∀ j ∈ sites ω A ∪ remote ω T n ∪ ((sites ω C \ sites ω b.W) \ b.record ω),
      gap q s/1000 ≤ ‖position ω i-position ω j‖ := by
  intro i hi j hj
  obtain ⟨hw,u,hu'⟩ := (b.mem_core ω).mp hi
  rcases Finset.mem_union.mp hj with hj|hj
  · exact b.guard _ ((mem_sites (hc.bounded.subset b.hW)).mp hw) _
      ((Finset.mem_union.mp hj).imp (mem_sites ha.bounded).mp
        (fun h => ((mem_remote ω).mp h).2))
  obtain ⟨hj,hnot⟩ := Finset.mem_sdiff.mp hj
  have hm := (mem_sites hc.bounded).mp (Finset.mem_sdiff.mp hj).1
  by_contra! h
  have he := norm_sub_le_norm_sub_add_norm_sub (position ω j) (position ω i) (b.port u).p
  rw [norm_sub_rev (position ω j) (position ω i)] at he
  have hg : 0 < gap q s := by unfold gap ρ; positivity
  have hy := (b.port u).near hs hu hm (by linarith only [h,he,hg,hu'])
  exact hnot (b.tip_le ω u (Finset.mem_inter.mpr ⟨hj,
    (mem_sites ((b.port u).window_lip q).bounded).mpr hy⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Belt
end
