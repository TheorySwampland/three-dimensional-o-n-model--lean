module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Main
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Cell

/-! Cover a lattice source by bounded-diameter patches of a coordinate
grid. One patch carries at least the corresponding share of the response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open Pressure (box_mem_iff box_card)

namespace Patch

def index (c : Site) (r : ℕ) (x : Site) : Site :=
  fun i => (x i - c i) / (r + 1 : ℕ)

variable {x y c : Site} {d r : ℕ} {T : Finset Site}

theorem index_mem (h : x - c ∈ box (d * (r+1))) : index c r x ∈ box d := by
  rw [box_mem_iff] at h ⊢
  intro i
  specialize h i
  rw [Pi.sub_apply, Nat.cast_mul] at h
  have hp : 0 < ((r+1 : ℕ) : ℤ) := by omega
  refine ⟨(Int.le_ediv_iff_mul_le hp).mpr ?_, Int.ediv_le_of_le_mul hp h.2⟩
  rw [neg_mul]
  exact h.1

theorem close (h : index c r x = index c r y) : x - y ∈ box r := by
  rw [box_mem_iff]
  intro i
  rw [Pi.sub_apply]
  have hp : 1 ≤ r + 1 := by omega
  have h₁ := (Decay.Deficit.grid_interval (a := c i) (u := x i) (i := (y i - c i) / (r+1 : ℕ)) hp).mpr
    (congrFun h i)
  have h₂ := (Decay.Deficit.grid_interval (a := c i) (u := y i) hp).mpr rfl
  omega

def piece (T : Finset Site) (c : Site) (r : ℕ) (i : ↥(T.image (index c r))) : Finset Site :=
  T.filter fun x => index c r x = i.val

theorem subset (i : ↥(T.image (index c r))) : piece T c r i ⊆ T :=
  Finset.filter_subset _ _

theorem cover (c : Site) (r : ℕ) (x : Site) (hx : x ∈ T) : ∃ i, x ∈ piece T c r i :=
  ⟨⟨_,Finset.mem_image_of_mem _ hx⟩, Finset.mem_filter.mpr ⟨hx,rfl⟩⟩

theorem center (i : ↥(T.image (index c r))) :
    ∃ y ∈ piece T c r i, ∀ x ∈ piece T c r i, x - y ∈ box r := by
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp i.property
  exact ⟨y,Finset.mem_filter.mpr ⟨hy,he⟩,fun _ hx =>
    close ((Finset.mem_filter.mp hx).2.trans he.symm)⟩

theorem count (hT : ∀ x ∈ T, x - c ∈ box (d * (r+1))) :
    Fintype.card ↥(T.image (index c r)) ≤ (2*d+1)^3 := by
  rw [Fintype.card_coe, ← box_card]
  apply Finset.card_le_card
  intro k hk
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
  exact index_mem (hT x hx)

end Patch

theorem supported_response_nonneg (D S T : Finset Site) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ latticeCross D (supported D S t) (supported D T t) :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (supported_nonneg _ _ ht x) (supported_nonneg _ _ ht y))
      (Stiffness.Slab.kernel_nonneg (by decide) (fun _ => NonGaussian.Threshold.betaChi_pos.le) _ _)

theorem exists_patch {d r : ℕ} {T : Finset Site} (c : Site)
    (hn : T.Nonempty) (hT : ∀ x ∈ T, x - c ∈ box (d * (r+1)))
    (D S : Finset Site) (t : ℝ) (ht : 0 < t) :
    ∃ (A : Finset Site) (y : Site), A ⊆ T ∧ y ∈ A ∧
      (∀ x ∈ A, x - y ∈ box r) ∧
      latticeCross D (supported D S t) (supported D T t) ≤
        ((2*d+1 : ℕ)^3 : ℕ) * latticeCross D (supported D S t) (supported D A t) := by
  let F (i : ↥(T.image (Patch.index c r))) :=
    latticeCross D (supported D S t) (supported D (Patch.piece T c r i) t)
  let _ : Nonempty ↥(T.image (Patch.index c r)) := (hn.image _).to_subtype
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  obtain ⟨y,hy,hclose⟩ := Patch.center i
  refine ⟨_,y,Patch.subset i,hy,hclose,?_⟩
  refine (latticeCross_cover _ ht.le Patch.subset (Patch.cover c r)).trans ?_
  have hsum := Finset.sum_le_card_nsmul Finset.univ F (F i) hi
  rw [nsmul_eq_mul,Finset.card_univ] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Patch.count hT)) (supported_response_nonneg _ _ _ ht.le))

theorem wall_nonempty {R : ℕ} (hR : 1 ≤ R) : (cubeWall R).Nonempty := by
  refine ⟨fun _ => (R : ℤ), Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩
  · rw [box_mem_iff]
    intro i
    omega
  · intro h
    have := (box_mem_iff _ _).mp h 0
    omega

/-- At fixed field strength a single patch of the far wall realizes at
least a fixed fraction of the response, independent of the wall radius. -/
theorem exists_wall_patch :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 200 ≤ R → ∀ (D S : Finset Site) (t : ℝ), 0 < t →
      ∃ (A : Finset Site) (y : Site), A ⊆ cubeWall R ∧ y ∈ cubeWall R ∧
        (∀ x ∈ A, ‖x - y‖ ≤ (R : ℝ)/200) ∧
        latticeCross D (supported D S t) (supported D (cubeWall R) t) ≤
          C * latticeCross D (supported D S t) (supported D A t) := by
  refine ⟨↑((2*200+1 : ℕ)^3), by positivity, ?_⟩
  intro R hR D S t ht
  have hbox (x : Site) (hx : x ∈ cubeWall R) : x - 0 ∈ box (200 * (R/200 + 1)) := by
    rw [sub_zero]
    exact box_le_box (by omega : R ≤ 200 * (R/200 + 1)) (Finset.mem_sdiff.mp hx).1
  obtain ⟨A,y,hA,hy,hclose,hbound⟩ :=
    exists_patch 0 (wall_nonempty (by omega : 1 ≤ R)) hbox D S t ht
  refine ⟨A,y,hA,hA hy,fun x hx => (Critical.mem_box_norm.mp (hclose x hx)).trans ?_,hbound⟩
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 200)]
  exact_mod_cast Nat.div_mul_le_self R 200

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
