module

public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Mirror

/-! The appropriate reflection for two given layers is through a layer when
the time difference is even and through bonds when it is odd. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open PhaseDiagram.Threshold
open FixedCenter.Large.Spectrum (Mirror len timeMirror sideMirror)

abbrev side (m : ℕ) (hm : 4 ≤ len m) : Side := ⟨len m, even_two_mul _, hm⟩

theorem exists_across_len (m : ℕ) (hm : 4 ≤ len m) (s t : ZMod (len m)) :
    ∃ R : Mirror (project (side m hm)) 2, Across s t R := by
  let n := (s-t).val
  have hn : n < 2 * (m+1) := ZMod.val_lt _
  let u : ZMod (len m) := ((n/2 : ℕ) : ZMod (len m))
  have hu : u.val ≤ m := by
    rw [show u.val = n / 2 from ZMod.val_cast_of_lt (by unfold len; omega)]
    omega
  have he : ((n : ℕ) : ZMod (len m)) = s - t := ZMod.natCast_zmod_val _
  let b := s-u
  have hb : s - b = u := sub_sub_cancel _ _
  by_cases hp : n = n/2 + n/2
  · have ha : s - t = u + u := by rw [← he, hp, Nat.cast_add]
    have hi : Function.Injective (![2,1,0] : Fin 3 → Fin 3) := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    let R := pull (d := 2) (along (L := side m hm) b) ![2,1,0] hi
      (along_step (L := side m hm) b) (timeMirror m (len m))
    refine ⟨R, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
    · intro x
      change -(x 2 - b) + b = s + t - x 2
      dsimp only [b]
      linear_combination ha
    · intro x hx
      change (x 2 - b).val ≤ m+1
      rw [hx, hb]
      exact Nat.le_succ_of_le hu
  · have ha : s - t = u + u + 1 := by
      rw [← he, show n = n/2 + n/2 + 1 by omega, Nat.cast_add_one, Nat.cast_add]
    have hi : Function.Injective (![0,2,1] : Fin 3 → Fin 3) := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    let R := pull (d := 2) (across (L := side m hm) b) ![0,2,1] hi
      (across_step (L := side m hm) b) (sideMirror (len m) m)
    refine ⟨R, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
    · intro x
      change -1 - (x 2 - b) + b = s + t - x 2
      dsimp only [b]
      linear_combination ha
    · intro x hx
      change (x 2 - b).val ≤ m
      rw [hx, hb]
      exact hu

/-- Time reflection on an even cubic torus between any prescribed layers. -/
theorem exists_across (L : Side) (s t : ZMod L.val) :
    ∃ R : Mirror (project L) 2, Across s t R := by
  rcases L with ⟨l, hl, hm⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = len m := by
    obtain ⟨k, hk⟩ := hl
    exact ⟨k - 1, by unfold len; omega⟩
  exact exists_across_len m hm s t

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end
