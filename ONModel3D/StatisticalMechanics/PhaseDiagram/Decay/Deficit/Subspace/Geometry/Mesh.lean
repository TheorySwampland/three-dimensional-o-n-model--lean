module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Cell

/-! Complete, pairwise disjoint ordinary layers and the enlarged exceptional region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Terminal

/-- A collection of complete layers in a common dyadic grid. The mirror itself
is kept separate and contributes no fine reading. -/
structure Mesh (A : ℝ) (R r : ℕ) (p : ℤ) (ε : ℝ) where
  g : ℕ
  W : ℕ
  scales : Scales A R r g W
  positive : 0 < ε
  B : ℕ
  one : 1 ≤ B
  number : (B:ℝ) + 1 ≤ (6 / Real.log 2) * Real.log r
  w : Fin B → ℕ
  d : Fin B → ℕ
  S : Fin B → Finset Site
  depths : ∀ l, g ≤ w l ∧ w l ≤ W
  apart : ∀ l l', l ≠ l' → 2 * w l ≤ w l' ∨ 2 * w l' ≤ w l
  side_eq : ∀ l, d l = side ε R (w l)
  range : ∀ l, S l ⊆ front₀ p (w l) (2 * w l) R
  below : ∀ l, ∀ x ∈ S l, x 0 < p + 2 * w l
  full : ∀ l, ∀ x ∈ S l, cell (origin p) (d l) x ⊆ S l
  cover : ∀ x ∈ zone A R r p False, x ∈ surface A R r p ∨ ∃ l, x ∈ S l

variable {A ε : ℝ} {R r g W : ℕ} {p : ℤ}

theorem Scales.mesh (h : Scales A R r g W) (p : ℤ) (he : 0 < ε) :
    Nonempty (Mesh A R r p ε) := by
  let w := depth g W
  let d := fun l => side ε R (w l)
  let S := fun l => complete (origin p) (d l) (strip p (w l) R)
  have hs (l) (x) (hx : x ∈ S l) : x ∈ front₀ p (w l) (2 * w l) R ∧ x 0 < p + 2 * w l := by
    have hw : 1 ≤ w l := h.first.trans (h.depth_mem l).1
    have hw' : w l ≤ R := (h.depth_mem l).2.trans (by have := h.small; omega)
    exact complete_strip hw hw' (side_dvd he.le hw hw' ⟨_, rfl⟩) (side_le he.le hw hw') hx
  refine ⟨g, W, h, he, levels g W, Nat.succ_pos _, h.log_levels, w, d, S,
    h.depth_mem, depth_apart, fun _ => rfl, fun l x hx => (hs l x hx).1,
    fun l x hx => (hs l x hx).2, fun _ _ hx => complete_full hx, fun x hx => ?_⟩
  exact (h.cover hx).imp_right fun ⟨l, hl⟩ => ⟨l, subset_complete _ (one_dyadic _) _ hl⟩

namespace Mesh

variable (M : Mesh A R r p ε)

/-- The exception is completed independently, starting at the first depth. -/
def far : Finset Site := complete (origin p) M.g (zone A R r p True)

theorem far_range : M.far ⊆ front₀ p M.g R R := M.scales.exception

theorem far_full (x : Site) (hx : x ∈ M.far) : cell (origin p) M.g x ⊆ M.far :=
  complete_full hx

theorem far_cover : zone A R r p True ⊆ M.far := subset_complete _ M.scales.first _

theorem width_pos (l) : 1 ≤ M.w l := M.scales.first.trans (M.depths l).1

theorem width_le (l) : M.w l ≤ R := (M.depths l).2.trans (by have := M.scales.small; omega)

theorem side_pos (l) : 1 ≤ M.d l := (one_dyadic _).trans_eq (M.side_eq l).symm

theorem side_le_width (l) : M.d l ≤ M.w l :=
  (M.side_eq l).trans_le (side_le M.positive.le (M.width_pos l) (M.width_le l))

theorem side_power (l) : ∃ n : ℕ, M.d l = 2^n := ⟨_, M.side_eq l⟩

theorem side_small (l) (hd : M.d l ≠ 1) : (M.d l:ℝ) ≤ ideal ε R (M.w l) := by
  rw [M.side_eq l] at hd ⊢
  exact Subspace.side_small hd

theorem side_large (l) : ideal ε R (M.w l) ≤ 2 * M.d l := by
  rw [M.side_eq l]
  exact (dyadic_gt _).le

/-- Include the mirror sites in a final piece indexed by none. -/
abbrev Part := Option (Fin M.B)

def sites : M.Part → Finset Site
  | none => surface A R r p
  | some l => M.S l

def height : M.Part → ℕ
  | none => M.g
  | some l => M.w l

def edge : M.Part → ℕ
  | none => M.g
  | some l => M.d l

theorem heights (i : M.Part) : M.g ≤ M.height i ∧ M.height i ≤ M.W := by
  cases i with
  | none => exact ⟨le_rfl, M.scales.le⟩
  | some l => exact M.depths l

theorem edges (i : M.Part) : 1 ≤ M.edge i ∧ M.edge i ≤ M.height i := by
  cases i with
  | none => exact ⟨M.scales.first, le_rfl⟩
  | some l => exact ⟨M.side_pos l, M.side_le_width l⟩

theorem ideal_upper (i : M.Part) : ideal ε R (M.height i) ≤ 2 * M.edge i := by
  cases i with
  | none =>
    refine (ideal_le M.positive.le M.scales.first ?_).trans ?_
    · have := M.scales.le
      have := M.scales.small
      omega
    · simp only [edge]; linarith [Nat.cast_nonneg (α := ℝ) M.g]
  | some l => exact M.side_large l

theorem complete_part (i : M.Part) (x) (hx : x ∈ M.sites i) :
    cell (origin p) (M.edge i) x ⊆ M.sites i := by
  cases i with
  | none => exact M.scales.face_full hx
  | some l => exact M.full l x hx

theorem thin (i : M.Part) : M.sites i ⊆ front₀ p 0 (2 * M.height i) R := by
  intro x hx
  cases i with
  | none =>
    have h := mem_front₀.mp (face_front hx)
    rw [mem_front₀]
    omega
  | some l =>
    have h := mem_front₀.mp (M.range l hx)
    rw [mem_front₀]
    exact ⟨by omega, h.2⟩

theorem disjoint (i j : M.Part) (h : i ≠ j) : Disjoint (M.sites i) (M.sites j) := by
  have h₀ (l) : Disjoint (surface A R r p) (M.S l) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have he := (mem_filter.mp hx).2
    have hn := (mem_front₀.mp (M.range l hy)).1
    have := M.width_pos l
    omega
  rcases i with _ | i <;> rcases j with _ | j
  · exact (h rfl).elim
  · exact h₀ j
  · exact (h₀ i).symm
  · refine disjoint_left.mpr fun x hx hy => ?_
    have hi := (mem_front₀.mp (M.range i hx)).1
    have hj := (mem_front₀.mp (M.range j hy)).1
    have hi' := M.below i x hx
    have hj' := M.below j x hy
    have hh := M.apart i j fun he => h (congrArg some he)
    omega

def whole : Finset Site := univ.biUnion M.sites

theorem part_subset (i : M.Part) : M.sites i ⊆ M.whole :=
  fun _ hx => mem_biUnion.mpr ⟨i, mem_univ _, hx⟩

theorem whole_cover : zone A R r p False ⊆ M.whole := by
  intro x hx
  rcases M.cover x hx with hf | ⟨l, hl⟩
  · exact M.part_subset none hf
  · exact M.part_subset (some l) hl

theorem whole_thin : M.whole ⊆ front₀ p 0 (2 * M.W) R := by
  intro x hx
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
  have h := mem_front₀.mp (M.thin i hi)
  have := (M.heights i).2
  rw [mem_front₀]
  omega

theorem whole_range : M.whole ⊆ front₀ p 0 R R := by
  intro x hx
  have h := mem_front₀.mp (M.whole_thin hx)
  have := M.scales.small
  rw [mem_front₀]
  omega

end Mesh

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
