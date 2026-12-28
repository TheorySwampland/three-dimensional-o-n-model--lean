module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Sides
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Support

/-! A common variation estimate for every protected subtable.
The outer spin window may be the true wall of the original cube,
which remains outside each of the annuli used by the update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)

def SectorTV (ω : Sample) (k : Label) (E : ℝ) : Prop :=
  ∀ i ∈ N.cut ω k, ∀ S : Finset Label, S ⊆ N.enlarged ω k →
    N.Complete ω (!k.1) i S →
      ∀ δ : ℝ, δ ∈ Set.Icc (1 / 65536) 1 → ∀ A B : Finset Site,
        A ⊆ N.band r ω i δ true → B ⊆ N.band r ω i δ false →
          N.meanTV W ν r ω k S A B ≤ E

variable {W ν r} {ω : Sample} {k i : Label} {S : Finset Label} {E : ℝ}

theorem band_one (r : ℕ) (ω : Sample) (i : Label) (b : Bool) :
    N.band r ω i 1 b = N.zone r ω i b := by
  ext x
  cases b <;> simp [band, zone]

theorem wall_subset (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) (hi : i ∈ N.cut ω k) :
    cubeWall r ⊆ N.zone r ω i false := by
  intro x hx
  obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
  refine (N.outer_zone _ _ _ _).mpr ⟨hx, fun hm => hn ?_⟩
  have h₀ : 102 * N.width ≤ (N.reach : ℝ) := Nat.le_ceil _
  have h₁ : 0 < N.reach := (Nat.cast_pos (α := ℝ)).mp (by linarith [N.width_four])
  have hd : x - N.anchor ω i ∈ box N.reach := by
    rw [mem_box_norm]
    change ‖x - N.anchor ω i‖ ≤ 40 * N.width at hm
    linarith [N.width_four]
  have hu := Displacement.add_mem hd (N.affected_anchor ha hi)
  rw [sub_add_cancel] at hu
  exact Cut.box_subset (by omega) hu

variable {N}

theorem SectorTV.zone (h : N.SectorTV W ν r ω k E) (hi : i ∈ N.cut ω k)
    (hs : S ⊆ N.enlarged ω k) (hc : N.Complete ω (!k.1) i S) {B : Finset Site}
    (hb : B ⊆ N.zone r ω i false) :
    N.meanTV W ν r ω k S (N.zone r ω i true) B ≤ E := by
  refine h i hi S hs hc 1 (by norm_num [Set.mem_Icc]) _ _ ?_ ?_
  · rw [N.band_one]
  rwa [N.band_one]

theorem SectorTV.distant (h : N.SectorTV W ν r ω k E) :
    N.meanTV W ν r ω k (N.patch ω k) (N.zone r ω k false) (N.zone r ω k true) ≤ E := by
  rw [N.meanTV_symm]
  exact h.zone (N.cut_self _ _) (Finset.subset_insert _ _) (N.complete_patch (N.cut_self _ _))
    (Finset.Subset.refl _)

theorem SectorTV.shell (h : N.SectorTV W ν r ω k E)
    (hs : N.patch ω k ⊆ S) (ht : S ⊆ N.enlarged ω k) : N.ShellTV W ν r ω k S E := by
  intro i hi δ hδ
  have hc : N.Complete ω (!k.1) i S := fun j hj h₁ => hs (N.complete_patch hi j hj h₁)
  refine h i hi S ht hc δ ?_ _ _ (Finset.Subset.refl _) (Finset.Subset.refl _)
  rcases hδ with rfl | rfl <;> norm_num [Set.mem_Icc]

theorem SectorTV.spin (h : N.SectorTV W ν r ω k E)
    (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0)
    {d : ℝ} (hE : 0 ≤ E) (hd : 2 * E ≤ d) :
    N.SpinTV W ν r (!k.1) ω k d := by
  refine N.spinTV_of_mean W ν r ?_ (h.distant.trans (le_trans ?_ hd))
  · intro i hi
    have hw := N.wall_subset hr ha hi
    have hc := N.complete_patch hi
    have hc' : N.Complete ω (!k.1) i (N.enlarged ω k) :=
      fun j hj he => Finset.mem_insert_of_mem (hc j hj he)
    rw [two_mul] at hd
    exact (add_le_add (h.zone hi (Finset.Subset.refl _) hc' hw)
      (h.zone hi (Finset.subset_insert _ _) hc hw)).trans hd
  exact le_mul_of_one_le_left hE one_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
