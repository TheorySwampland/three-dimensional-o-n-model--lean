module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Chord
import Mathlib.Tactic.Linarith

/-! Rigid comparisons at the two ends of the subdivision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Real Set
open Latitude (belt)

variable {h : ℝ} {k : ℕ}

def straightAt (F : Readout) (h : ℝ) (j : ℕ) (z : ℝ × ℝ) :=
  straight (F z) z (span z.1 h j)

def pitch (h : ℝ) (k : ℕ) (θ : ℝ) := tilt (distance θ h) k

theorem small_half (hh : h ∈ Ioc (0:ℝ) (1/1000)) (j : ℕ) {θ : ℝ} (ht : θ ∈ belt) :
    span θ h j/2 ∈ Icc 0 (1/100) := by
  obtain ⟨hl,hu⟩ := span_bounds ht hh j
  exact ⟨(half_pos hl).le,by linarith only [hu,hh.2]⟩

theorem small_pitch (hh : h ∈ Ioc (0:ℝ) (1/1000)) (hk : 1 ≤ k) {θ : ℝ} (ht : θ ∈ belt) :
    pitch h k θ ∈ Icc 0 (1/100) := by
  unfold pitch
  obtain ⟨hl,hu⟩ := tilt_bounds ht hh hk
  exact ⟨by linarith only [hl,hh.1],by linarith only [hu,hh.2]⟩

theorem Requires.straight {d : ℝ → ℝ} {φ ψ : ℝ} {j : ℕ}
    (hh : h ∈ Ioc (0:ℝ) (1/1000)) (hd : Allowed d)
    (hc : ∀ θ ∈ belt, sin (d θ)*|sin ((φ-ψ)/2)| = sin (span θ h j/2)) :
    Requires fun t => ∀ F : Readout, Congruence.Law F t →
      Same (fun z => rise (F z) z (d z.1) φ ψ) (straightAt F h j) := by
  have he : Allowed (fun θ => span θ h j/2) :=
    fun _ ht => mem_insert_of_mem _ (small_half hh j ht)
  refine Requires.equal_rises (α := π) (β := 0) hd he
    (fun θ ht => (hc θ ht).trans (normal_chord _).symm) fun θ ht => ?_
  rw [hc θ ht]
  exact (sin_le (small_half hh j ht).1).trans (small_half hh j ht).2

theorem Requires.initial (hh : h ∈ Ioc (0:ℝ) (1/1000)) (s : ℝ) :
    Requires fun t => ∀ F : Readout, Congruence.Law F t →
      Same (fun z => rise (F z) z z.1 s (s+h)) (straightAt F h 0) :=
  Requires.straight (d := fun θ => θ) hh (fun _ _ => mem_insert _ _)
    (fun _ ht => initial_chord ht hh s)

theorem Requires.last (hh : h ∈ Ioc (0:ℝ) (1/1000)) (hk : 1 ≤ k) (i : ℕ) :
    Requires fun t => ∀ F : Readout, Congruence.Law F t →
      Same (fun z => rise (F z) z (pitch h k z.1) (mark k i) (mark k (i+1))) (straightAt F h k) :=
  Requires.straight (d := pitch h k) hh (fun _ ht => mem_insert_of_mem _ (small_pitch hh hk ht))
    (fun _ ht => last_chord ht hh hk i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
