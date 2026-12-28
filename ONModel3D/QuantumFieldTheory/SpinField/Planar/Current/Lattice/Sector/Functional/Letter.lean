module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Definition

/-!
# Translations and reflections of words
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional

open QFTInfra.Foundation
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound (Base)

variable {w v : Word} {x y p : Point 2}

@[simp] theorem mirror_zero_coord (p : Point 2) : mirror p 0 = -(p 0) := by simp [mirror]

theorem mirror_ne_coord (p : Point 2) {i : Fin 3} (h : i ≠ 0) : mirror p i = p i := by
  simp [mirror, Function.update_of_ne h]

@[simp] theorem mirror_mirror (p : Point 2) : mirror (mirror p) = p := by
  funext i
  by_cases h : i = 0
  · subst i
    simp
  · rw [mirror_ne_coord _ h, mirror_ne_coord _ h]

theorem mirror_injective : Function.Injective mirror :=
  Function.Involutive.injective mirror_mirror

theorem mirror_fixed (h : p 0 = 0) : mirror p = p := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp [h]
  · exact mirror_ne_coord _ hi

theorem mirror_norm (p : Point 2) : ‖mirror p‖ = ‖p‖ := by
  have h (p : Point 2) : ‖mirror p‖ ≤ ‖p‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    by_cases hi : i = 0
    · subst i
      rw [mirror_zero_coord, norm_neg]
      exact norm_le_pi_norm p 0
    · rw [mirror_ne_coord _ hi]
      exact norm_le_pi_norm p i
  refine le_antisymm (h p) ?_
  simpa using h (mirror p)

theorem mirror_add (p x : Point 2) : mirror (p + x) = mirror p + mirror x := by
  funext i
  by_cases h : i = 0
  · subst i
    simp only [mirror_zero_coord, Pi.add_apply]
    ring
  · simp only [mirror_ne_coord _ h, Pi.add_apply]

@[simp] theorem shift_add_word (x : Point 2) (w v : Word) :
    shift x (w + v) = shift x w + shift x v := Multiset.map_add _ _ _

@[simp] theorem flip_add_word (w v : Word) : flip (w + v) = flip w + flip v :=
  Multiset.map_add _ _ _

@[simp] theorem shift_spinAt (i : Fin 2) (p x : Point 2) :
    shift x (spinAt i p) = spinAt i (p + x) := Multiset.map_singleton _ _

@[simp] theorem shift_bondAt (i : Fin 3) (p x : Point 2) :
    shift x (bondAt i p) = bondAt i (p + x) := Multiset.map_singleton _ _

@[simp] theorem flip_spinAt (i : Fin 2) (p : Point 2) : flip (spinAt i p) = spinAt i (mirror p) :=
  Multiset.map_singleton _ _

@[simp] theorem flip_bondAt (i : Fin 3) (p : Point 2) : flip (bondAt i p) = bondAt i (mirror p) :=
  Multiset.map_singleton _ _

theorem shift_shift (x y : Point 2) (w : Word) : shift x (shift y w) = shift (y + x) w := by
  simp only [shift, Multiset.map_map, Function.comp_def, add_assoc]

theorem shift_zero (w : Word) : shift 0 w = w := by
  simp [shift]

@[simp] theorem flip_flip (w : Word) : flip (flip w) = w := by
  simp only [flip, Multiset.map_map, Function.comp_def, mirror_mirror, Multiset.map_id']

theorem flip_shift (x : Point 2) (w : Word) : flip (shift x w) = shift (mirror x) (flip w) := by
  simp only [flip, shift, Multiset.map_map, Function.comp_def, mirror_add]

theorem separated_shift (x : Point 2) : Separated (shift x w) ↔ Separated w := by
  unfold Separated shift
  rw [Multiset.map_map]
  have h : (Prod.snd ∘ fun a : Letter => (a.1, a.2 + x)) = (fun p => p + x) ∘ Prod.snd := rfl
  rw [h, ← Multiset.map_map]
  exact Multiset.nodup_map_iff_of_injective (add_left_injective x)

theorem separated_flip : Separated (flip w) ↔ Separated w := by
  unfold Separated flip
  rw [Multiset.map_map]
  have h : (Prod.snd ∘ fun a : Letter => (a.1, mirror a.2)) = mirror ∘ Prod.snd := rfl
  rw [h, ← Multiset.map_map]
  exact Multiset.nodup_map_iff_of_injective mirror_injective

theorem separated_add : Separated (w + v) ↔ Separated w ∧ Separated v ∧
    ∀ a ∈ w, ∀ b ∈ v, a.2 ≠ b.2 := by
  unfold Separated
  rw [Multiset.map_add, Multiset.nodup_add]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Multiset.disjoint_left]
  constructor
  · intro h a ha b hb he
    exact h (Multiset.mem_map_of_mem _ ha) (he ▸ Multiset.mem_map_of_mem _ hb)
  · intro h p hp hq
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
    obtain ⟨b, hb, he⟩ := Multiset.mem_map.mp hq
    exact h a ha b hb he.symm

theorem separated_spinAt (i : Fin 2) (p : Point 2) : Separated (spinAt i p) :=
  Multiset.nodup_singleton _

theorem separated_bondAt (i : Fin 3) (p : Point 2) : Separated (bondAt i p) :=
  Multiset.nodup_singleton _

theorem magnetic_spinAt (i : Fin 2) (p : Point 2) : Magnetic (spinAt i p) := by
  intro a ha
  rw [Multiset.mem_singleton.mp ha]
  exact ⟨i, rfl⟩

theorem Magnetic.add (h : Magnetic w) (h' : Magnetic v) : Magnetic (w + v) := fun a ha =>
  (Multiset.mem_add.mp ha).elim (h a) (h' a)

theorem Magnetic.shift (h : Magnetic w) (x : Point 2) : Magnetic (Functional.shift x w) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
  exact h b hb

theorem Magnetic.flip (h : Magnetic w) : Magnetic (Functional.flip w) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
  exact h b hb

theorem Magnetic.sign (h : Magnetic w) : normalSign w = 1 := by
  refine Multiset.prod_eq_one fun c hc => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hc
  obtain ⟨i, hi⟩ := h a ha
  simp [hi]

theorem normalSign_add (w v : Word) : normalSign (w + v) = normalSign w * normalSign v := by
  simp only [normalSign, Multiset.map_add, Multiset.prod_add]

theorem normalSign_bond (i : Fin 3) (p : Point 2) :
    normalSign (bondAt i p) = if i = 0 then -1 else 1 := by
  simp [normalSign, bondAt]

theorem card_shift (x : Point 2) (w : Word) : Multiset.card (shift x w) = Multiset.card w :=
  Multiset.card_map _ _

theorem card_flip (w : Word) : Multiset.card (flip w) = Multiset.card w := Multiset.card_map _ _

theorem color_add (j : Fin 2) (w v : Word) : color j (w + v) = color j w + color j v :=
  Multiset.countP_add _ _ _

theorem color_shift (j : Fin 2) (x : Point 2) (w : Word) : color j (shift x w) = color j w := by
  unfold color shift
  rw [Multiset.countP_map, Multiset.countP_eq_card_filter]

theorem color_flip (j : Fin 2) (w : Word) : color j (flip w) = color j w := by
  unfold color flip
  rw [Multiset.countP_map, Multiset.countP_eq_card_filter]

/-- A word has bounded extent. -/
theorem exists_extent (w : Word) : ∃ r : ℝ, 0 ≤ r ∧ ∀ a ∈ w, ‖a.2‖ ≤ r := by
  induction w using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, fun a ha => (Multiset.notMem_zero a ha).elim⟩
  | cons a w ih =>
    obtain ⟨r, hr, h⟩ := ih
    refine ⟨max r ‖a.2‖, hr.trans (le_max_left _ _), fun b hb => ?_⟩
    rcases Multiset.mem_cons.mp hb with rfl | hb
    · exact le_max_right _ _
    · exact (h b hb).trans (le_max_left _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional
end
