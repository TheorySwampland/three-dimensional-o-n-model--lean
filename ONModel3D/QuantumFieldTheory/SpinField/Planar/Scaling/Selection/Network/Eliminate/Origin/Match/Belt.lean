module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Belt.Rooted
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! The full reference boxes fit between the two annular cuts. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open StatisticalMechanics Stress.Fixed Stress.Fixed.Construction.Mesh.Root

private theorem neighborhood_mono {A B : Finset Site} (h : A ⊆ B) :
    neighborhood A ⊆ neighborhood B :=
  Finset.union_subset_union h (Finset.union_subset_union
    (Finset.image_mono Prod.fst (incident_mono h)) (Finset.image_mono target (incident_mono h)))

private theorem shell_subset_annulus {r s : ℕ} (h₁ : s / 2 ≤ r) (h₂ : 2 * r ≤ 4 * 256 * s) :
    Stress.Fixed.shell r ⊆ annulus 256 s := by
  intro x hx
  obtain ⟨hIn, hOut⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨Critical.Cut.box_subset h₂ hIn,
    fun hh => hOut (Critical.Cut.box_subset h₁ hh)⟩

private theorem good_reference_bounds {L s : ℕ} (h : 1000 * (Block.width L : ℝ) ≤ s)
    {v x : Site} (hv : v ∈ good (Block.count L s))
    (hx : x ∈ move (Block.center 0 L v) (box (4 * (5 * Block.width L)))) :
    (s : ℝ) < ‖x‖ ∧ ‖x‖ ≤ 40 * (s : ℝ) := by
  let n := Block.count L s
  let w := (Block.width L : ℝ)
  have hw : 0 ≤ w := Nat.cast_nonneg _
  obtain ⟨hn, hs₁, hs₂⟩ := Block.count_bounds h
  have hNW : (1000 : ℝ) * w ≤ (n : ℝ) * w :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hw
  obtain ⟨hI, hB⟩ := Finset.mem_sdiff.mp hv
  have hvl : (11 * (n : ℝ) + 10) < ‖v‖ := by
    unfold bad at hB
    rw [Critical.mem_box_norm, not_le] at hB
    push_cast at hB
    exact hB
  have hvu : ‖v‖ ≤ 20 * (n : ℝ) + 10 := by
    unfold Block.interior at hI
    rw [Critical.mem_box_norm] at hI
    push_cast at hI
    exact hI
  have hCenter : ‖Block.center 0 L v‖ = w * ‖v‖ := by
    simpa [Block.center] using Block.center_dist 0 L v 0
  have hNear : ‖x - Block.center 0 L v‖ ≤ 20 * w := by
    have hd := (Block.mem_move_box ..).mp hx
    push_cast at hd
    linarith only [hd, show w = (Block.width L : ℝ) by rfl]
  change (s : ℝ) < ‖x‖ ∧ ‖x‖ ≤ 40 * (s : ℝ)
  change (1000 : ℝ) * w ≤ s at h
  change (n : ℝ) * w ≤ s at hs₁
  change (s : ℝ) < ((n : ℝ) + 1) * w at hs₂
  have hcl := mul_le_mul_of_nonneg_left hvl.le hw
  have hcu := mul_le_mul_of_nonneg_left hvu hw
  have hlo := norm_le_norm_sub_add (Block.center 0 L v) x
  have hhi := norm_le_norm_sub_add x (Block.center 0 L v)
  rw [hCenter, norm_sub_rev (Block.center 0 L v) x] at hlo
  rw [hCenter] at hhi
  constructor
  · linarith only [hcl, hlo, hNear, hs₂, hNW, hw]
  · linarith only [hcu, hhi, hNear, hs₁, h, hw]

theorem belt {L s : ℕ} (h : 1000 * (Block.width L : ℝ) ≤ s) :
    Belt L (Block.count L s) s := by
  let n := Block.count L s
  have hs : 1 ≤ s := by
    have hw : (1 : ℝ) ≤ (Block.width L : ℝ) := by
      exact_mod_cast (show 1 ≤ Block.width L from Block.width_pos L)
    have hS : (1 : ℝ) ≤ s := by linarith only [h, hw]
    exact_mod_cast hS
  have hBall (v : Site) :
      Block.ball 0 L v 4 ⊆ move (Block.center 0 L v) (box (4 * (5 * Block.width L))) := by
    unfold Block.ball
    apply Finset.map_subset_map.mpr
    apply Critical.Cut.box_subset
    unfold Block.width
    omega
  have hReference (v : Site) (hv : v ∈ good n) :
      move (Block.center 0 L v) (box (4 * (5 * Block.width L))) ⊆ annulus 256 s := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := good_reference_bounds h hv hx
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [Critical.mem_box_norm]
      push_cast
      linarith only [hhi, Nat.cast_nonneg (α := ℝ) s]
    · intro hHole
      exact (not_le_of_gt hlo) (Critical.mem_box_norm.mp
        (Critical.Cut.box_subset (Nat.div_le_self s 2) hHole))
  refine ⟨hReference, ?_, fun v hv => (hBall v).trans (hReference v hv),
    ?_, ?_, shell_subset_annulus (by omega) (by omega),
    shell_subset_annulus (by omega) (by omega), ?_, ?_⟩
  · intro v hv
    refine Finset.disjoint_left.mpr fun x hx hHole => ?_
    have hlo := (good_reference_bounds h hv (hBall v hx)).1
    have hsmall := Critical.Activation.neighborhood_box (s / 2) hHole
    exact (not_le_of_gt hlo) (Critical.mem_box_norm.mp
      (Critical.Cut.box_subset (by omega : s / 2 + 1 ≤ s) hsmall))
  · intro x hx
    have hN := Critical.mem_box_norm.mp (Finset.mem_sdiff.mp hx).1
    apply Block.core_contains h 0
    change ‖x - (0 : Site)‖ ≤ 3 * (s : ℝ)
    rw [sub_zero]
    push_cast at hN
    linarith only [hN, Nat.cast_nonneg (α := ℝ) s]
  · refine Finset.disjoint_left.mpr fun x hx hInside => ?_
    have hX := (Finset.mem_sdiff.mp hx).2
    have hN : ¬ ‖x - (0 : Site)‖ ≤ 40 * (s : ℝ) := by
      intro he
      apply hX
      rw [Critical.mem_box_norm]
      rw [sub_zero] at he
      push_cast
      linarith only [he, Nat.cast_nonneg (α := ℝ) s]
    exact Block.outside_interior h 0 hN hInside
  · have hSub : Block.region 0 L (Block.interior n) ⊆ box (40 * s) := by
      intro x hx
      have ht := Block.shell_inside h 0
        (Block.region_mono (Critical.Cut.box_subset (by change 20 * Block.count L (s : ℝ) + 10 ≤ _; omega)) hx)
      change ‖x - (0 : Site)‖ ≤ 40 * (s : ℝ) at ht
      simpa only [Critical.mem_box_norm, sub_zero, Nat.cast_mul, Nat.cast_ofNat] using ht
    exact (neighborhood_mono hSub).trans
      ((Critical.Activation.neighborhood_box _).trans (Critical.Cut.box_subset (by omega)))
  · exact (Critical.Activation.neighborhood_box _).trans (Critical.Cut.box_subset (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
end
