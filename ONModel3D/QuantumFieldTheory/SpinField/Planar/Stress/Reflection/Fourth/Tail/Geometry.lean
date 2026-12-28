module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Variable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Mirror
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Record

/-! # Two retained collars with arbitrary ambient volume and inner cutoff -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology
open Classical

open WallGate WallGate.Angle

variable {t u s L n r R : ℕ} {Ω : Finset Site} {x y : Site} {i : Fin 2}

def annulus (u L : ℕ) := box L \ box u

def near (s u L : ℕ) (i : Fin 2) : Stage :=
  ⟨s, L, i, annulus u L ∩ box (2 * s), cubeWall (u+1) ∪ cubeWall (2 * s)⟩

def far (s u L : ℕ) (i : Fin 2) : Stage :=
  ⟨s, L, i, annulus u L \ box (L / 2 - 1), cubeWall (L / 2) ∪ cubeWall L⟩

theorem inc_window (hu : t ≤ u) (hn : L ≤ n) : window u L ⊆ window t n := by
  intro x hx
  obtain ⟨hl, hi⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨box_le_box hn hl, fun he =>
    hi (box_le_box (Nat.mul_le_mul_left 4 hu) he)⟩

theorem stay_in (hr : 1 ≤ r) (hx : x ∈ box r) (hw : x ∉ cubeWall r)
    (h : dist x y ≤ 1) : y ∈ box r :=
  Band.step_box hr (by
    by_contra he
    exact hw (Finset.mem_sdiff.mpr ⟨hx, he⟩)) h

theorem stay_out (hr : 1 ≤ r) (hx : x ∉ box (r-1)) (hw : x ∉ cubeWall r)
    (h : dist x y ≤ 1) : y ∉ box (r-1) :=
  fun hy => hw (Finset.mem_sdiff.mpr ⟨Band.step_box hr hy ((dist_comm _ _).trans_le h), hx⟩)

theorem near_good (hs : 1 ≤ s) (hl : 16 * s ≤ L) (ha : annulus u L ⊆ Ω)
    (i : Fin 2) : (near s u L i).Good (annulus u L) Ω where
  sub := Finset.inter_subset_left
  inc := ha
  keep := fun _ hx _ hy => Or.inl ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hy).2⟩
  both := by
    intro x hx y hy h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨fun _ => Finset.mem_inter.mpr ⟨hy, h₂⟩,
        fun _ => Finset.mem_inter.mpr ⟨hx, h₁⟩⟩
    · have hb := box_le_box (by omega : 2 * s ≤ L / 2 - 1)
      exact ⟨fun h => (h₁ (hb (Finset.mem_inter.mp h).2)).elim,
        fun h => (h₂ (hb (Finset.mem_inter.mp h).2)).elim⟩
  stay := by
    intro x hx hf y _ hxy
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hx
    have h₁ := stay_in (by omega : 1 ≤ 2 * s) hb
      (fun h => hf (Finset.mem_union.mpr (.inr h))) hxy
    have h₂ := stay_out (Nat.succ_pos u) (Finset.mem_sdiff.mp ha).2
      (fun h => hf (Finset.mem_union.mpr (.inl h))) hxy
    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨box_le_box (by omega : 2 * s ≤ L) h₁, h₂⟩, h₁⟩

theorem far_good (hs : 2 * (u+1) ≤ s) (hl : 16 * s ≤ L) (ha : annulus u L ⊆ Ω)
    (i : Fin 2) : (far s u L i).Good (annulus u L) Ω where
  sub := Finset.sdiff_subset
  inc := ha
  keep := fun _ hx _ hy => Or.inr ⟨(Finset.mem_sdiff.mp hx).2, (Finset.mem_sdiff.mp hy).2⟩
  both := by
    intro x hx y hy h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hb := box_le_box (by omega : 2 * s ≤ L / 2 - 1)
      exact ⟨fun h => ((Finset.mem_sdiff.mp h).2 (hb h₁)).elim,
        fun h => ((Finset.mem_sdiff.mp h).2 (hb h₂)).elim⟩
    · exact ⟨fun _ => Finset.mem_sdiff.mpr ⟨hy, h₂⟩,
        fun _ => Finset.mem_sdiff.mpr ⟨hx, h₁⟩⟩
  stay := by
    intro x hx hf y _ hxy
    obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hx
    have h₁ := stay_in (by omega : 1 ≤ L) (Finset.mem_sdiff.mp ha).1
      (fun h => hf (Finset.mem_union.mpr (.inr h))) hxy
    have h₂ := stay_out (by omega : 1 ≤ L / 2) hb
      (fun h => hf (Finset.mem_union.mpr (.inl h))) hxy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨h₁, fun h => h₂ (box_le_box (by omega : u ≤ L / 2 - 1) h)⟩, h₂⟩

theorem wall_gap (hx : x ∈ cubeWall r) (hy : y ∈ cubeWall R)
    (h : r + n ≤ R ∨ R + n ≤ r) : (n:ℝ) ≤ ‖y-x‖ := by
  have he := abs_norm_sub_norm_le y x
  rw [Thin.wall_norm hx, Thin.wall_norm hy] at he
  refine le_trans ?_ he
  rcases h with h|h
  · have h' : (r:ℝ) + n ≤ R := by exact_mod_cast h
    exact (le_sub_iff_add_le'.mpr h').trans (le_abs_self _)
  · have h' : (R:ℝ) + n ≤ r := by exact_mod_cast h
    exact le_trans (by linarith : (n:ℝ) ≤ -((R:ℝ) - r)) (neg_le_abs _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
