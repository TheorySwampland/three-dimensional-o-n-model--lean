module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball

/-! Thicken an arbitrary set by twice the observation scale. Both ends
of every deleted bond are separated from either observation, including
at scale one. The two surviving volumes each contain a full neighbourhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Shell.Delete (cut)
open XY.Current (internalBonds mem_internal)
open Critical (mem_box_norm)

variable {A B : Finset Site} {x : Site} {n M : ℕ}

def thick (A : Finset Site) (n : ℕ) := A.biUnion fun x => move x (box n)

def belt (A : Finset Site) (n : ℕ) := neighborhood (thick A (2*n)) \ thick A n

theorem mem_thick : x ∈ thick A n ↔ ∃ a ∈ A, dist x a ≤ n := by
  simp only [thick, Finset.mem_biUnion, Stiffness.Walk.mem_ball]

theorem near (hx : x ∈ neighborhood A) : ∃ a ∈ A, dist x a ≤ 1 := by
  have step (e : Site × Fin 3) : dist e.1 (target e) ≤ 1 := by
    rw [target, dist_comm, dist_eq_norm, add_comm e.1, add_sub_cancel_right, Pi.norm_single]
    simp
  have center (y : Site) (hy : y ∈ A) : ∃ a ∈ A, dist y a ≤ 1 :=
    ⟨y, hy, by simp⟩
  rcases Finset.mem_union.mp hx with h | h
  · exact center _ h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    exact (mem_incident.mp he).elim (center _) (fun h => ⟨_, h, step e⟩)
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
  exact (mem_incident.mp he).elim (fun h => ⟨_, h, by rw [dist_comm]; exact step e⟩) (center _)

theorem inside (hn : 1 ≤ n) : neighborhood A ⊆ thick A (2*n) := by
  intro x hx
  obtain ⟨a, ha, he⟩ := near hx
  exact mem_thick.mpr ⟨_, ha, he.trans (by exact_mod_cast (show 1 ≤ 2*n by omega))⟩

theorem outside (hn : 1 ≤ n) (hs : ∀ a ∈ A, ∀ b ∈ B, 4*(n:ℝ) ≤ ‖a-b‖) :
    Disjoint (neighborhood B) (thick A (2*n)) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨a, ha, he⟩ := mem_thick.mp hy
  obtain ⟨b, hb, hf⟩ := near hx
  have hu := hs a ha b hb
  rw [← dist_eq_norm] at hu
  rw [dist_comm] at he
  push_cast at he
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [h, hu, he, hf, dist_triangle a x b]

theorem ends (hn : 1 ≤ n) : cut (thick A (2*n)) ⊆ internalBonds (belt A n) := by
  intro e he
  obtain ⟨hi, ho⟩ := Finset.mem_sdiff.mp he
  have h : neighborhood (thick A n) ⊆ thick A (2*n) := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := near hx
    obtain ⟨a, ha, he⟩ := mem_thick.mp hy
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine mem_thick.mpr ⟨_, ha, (dist_triangle x y a).trans ?_⟩
    push_cast
    linarith
  have he' (hm : e.1 ∈ thick A n ∨ target e ∈ thick A n) : False := by
    obtain ⟨h₁,h₂⟩ := endpoints_mem (mem_incident.mpr hm)
    exact ho (mem_internal.mpr ⟨h h₁, h h₂⟩)
  exact mem_internal.mpr ⟨Finset.mem_sdiff.mpr ⟨(endpoints_mem hi).1, fun j => he' (.inl j)⟩,
    Finset.mem_sdiff.mpr ⟨(endpoints_mem hi).2, fun j => he' (.inr j)⟩⟩

theorem close (hn : 1 ≤ n) (hx : x ∈ belt A n) : ∃ a ∈ A, dist x a ≤ 3*n := by
  obtain ⟨y, hy, hd⟩ := near (Finset.mem_sdiff.mp hx).1
  obtain ⟨a, ha, he⟩ := mem_thick.mp hy
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨_, ha, (dist_triangle x y a).trans ?_⟩
  push_cast at he
  linarith

theorem size (hn : 1 ≤ n) (ha : A ⊆ box (M*n)) (hx : x ∈ belt A n) :
    ‖x‖ ≤ ((M:ℝ)+3)*n := by
  obtain ⟨a, h, he⟩ := close hn hx
  have hu := mem_box_norm.mp (ha h)
  push_cast at hu
  rw [← dist_zero_right]
  refine (dist_triangle x a 0).trans ?_
  rw [dist_zero_right]
  linarith only [he, hu]

theorem gap (hn : 1 ≤ n) (hs : ∀ a ∈ A, ∀ b ∈ B, 4*(n:ℝ) ≤ ‖a-b‖)
    (hx : x ∈ belt A n) {y : Site} (hy : y ∈ A ∪ B) : (n:ℝ) ≤ ‖y-x‖ := by
  rw [← dist_eq_norm]
  rcases Finset.mem_union.mp hy with h | h
  · rw [dist_comm]
    exact le_of_not_gt fun he => (Finset.mem_sdiff.mp hx).2 (mem_thick.mpr ⟨_, h, he.le⟩)
  obtain ⟨a, ha, he⟩ := close hn hx
  have hu := hs a ha y h
  rw [← dist_eq_norm, dist_comm] at hu
  linarith only [he, hu, dist_triangle y x a]

theorem away (hn : 1 ≤ n) (hs : ∀ a ∈ A, ∀ b ∈ B, 4*(n:ℝ) ≤ ‖a-b‖) :
    Disjoint (belt A n) (A ∪ B) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have h := gap hn hs hx hy
  rw [sub_self, norm_zero] at h
  exact (Nat.cast_pos.mpr hn).not_ge h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut
end
