module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Pattern

/-! Densities of the jumps of the two parts of the alternating table, and
the antiperiodicity of the second part along the first direction,
center/frequency.md, lines 56–62. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Fold (square period)

variable {P L L' K : ℕ}

abbrev axis (k : Fin 3) : Site := Pi.single k 1

theorem hit_periodic {m : ℕ} {a : Site → ℤ}
    (ha : ∀ x z : Site, ∃ b : ℤ, a (x + (P : ℤ) • z) = a x + m * b) :
    Periodic P fun x => hit m (a x) := by
  intro x z
  obtain ⟨b,hb⟩ := ha x z
  change hit m (a (x + (P : ℤ) • z)) = hit m (a x)
  rw [hb,hit,hit]
  exact if_congr (Int.dvd_add_left (Dvd.intro b rfl)) rfl rfl

theorem dvd_period : K ∣ period L L' K ∧ L ∣ period L L' K ∧ L' ∣ period L L' K := by
  unfold period
  exact ⟨⟨4 * L * L',by ring⟩,⟨4 * K * L',by ring⟩,⟨4 * K * L,by ring⟩⟩

theorem layerIndex_translate (hK : 0 < K) (hP : 2 * K ∣ P) (x z : Site) :
    ∃ b : ℤ, layerIndex K (x + (P : ℤ) • z) = layerIndex K x + 2 * b ∧ (P : ℤ) * (z 0 + z 1) =
      2 * b * K := by
  obtain ⟨c,rfl⟩ := hP
  refine ⟨c * (z 0 + z 1),?_,by push_cast; ring⟩
  unfold layerIndex
  have h : (x + ((2 * K * c : ℕ) : ℤ) • z) 0 + (x + ((2 * K * c : ℕ) : ℤ) • z) 1 =
      x 0 + x 1 + 2 * (c * (z 0 + z 1)) * K := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    push_cast
    ring
  rw [h,Int.add_mul_ediv_right _ _ (by exact_mod_cast hK.ne')]

/-- The step through a layer boundary. -/
theorem average_layer (hP0 : 0 < P) (hK : 0 < K) (hP : K ∣ P) :
    average P (fun x => hit K (x 0 + x 1 + 1)) ≤ 1 / K := by
  refine average_hit hP0 hK (a := fun x => x 0 + x 1 + 1)
    (hit_periodic fun x z => ?_) (axis 0) (Or.inl rfl) fun x s => ?_
  · obtain ⟨c,rfl⟩ := hP
    refine ⟨c * (z 0 + z 1),?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    push_cast
    ring
  · simp
    ring

theorem average_last (hP0 : 0 < P) (hL : 0 < L') (hP : L' ∣ P) :
    average P (fun x => hit L' (x 2 + 1)) ≤ 1 / L' := by
  refine average_hit hP0 hL (a := fun x => x 2 + 1)
    (hit_periodic fun x z => ?_) (axis 2) (Or.inl rfl) fun x s => ?_
  · obtain ⟨c,rfl⟩ := hP
    refine ⟨c * z 2,?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    push_cast
    ring
  · simp
    ring

/-- The antidiagonal step, which keeps the layer. -/
def slide : Site := axis 1 - axis 0

theorem slide_index (x : Site) (s : ℕ) : layerIndex K (x + (s : ℤ) • slide) = layerIndex K x := by
  unfold layerIndex
  congr 1
  simp [slide]
  ring

theorem average_wave (hP0 : 0 < P) (hK : 0 < K) (hL : 0 < L) (hP : period L L' K ∣ P) :
    average P (fun x => hit L (x 1 + 1 - layerIndex K x / 2 * K)) ≤ 1 / L := by
  have h2K : 2 * K ∣ P := Dvd.dvd.trans ⟨2 * L * L',by unfold period; ring⟩ hP
  refine average_hit hP0 hL (a := fun x => x 1 + 1 - layerIndex K x / 2 * K)
    (hit_periodic fun x z => ?_) slide
      (Or.inl rfl) fun x s => ?_
  · obtain ⟨b,h1,h2⟩ := layerIndex_translate hK h2K x z
    obtain ⟨c,rfl⟩ := hP
    refine ⟨2 * K * L' * c * (z 1 - z 0),?_⟩
    rw [h1,Int.add_mul_ediv_left _ _ two_ne_zero]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have h3 : ((period L L' K * c : ℕ) : ℤ) = 4 * K * L * L' * c := by
      unfold period
      push_cast
      ring
    rw [h3] at h2 ⊢
    have h4 : (2:ℤ) * (4 * K * L * L' * c * z 1 - b * K) =
        2 * (L * (2 * K * L' * c * (z 1 - z 0))) := by linear_combination h2
    have h5 := mul_left_cancel₀ (two_ne_zero) h4
    linear_combination h5
  · rw [slide_index]
    simp [slide]
    ring

theorem average_mirror (hP0 : 0 < P) (hK : 0 < K) (hL : 0 < L) (hP : period L L' K ∣ P) :
    average P (fun x => hit L ((layerIndex K x / 2 + 1) * K - x 0)) ≤ 1 / L := by
  have h2K : 2 * K ∣ P := Dvd.dvd.trans ⟨2 * L * L',by unfold period; ring⟩ hP
  refine average_hit hP0 hL (a := fun x => (layerIndex K x / 2 + 1) * K - x 0)
    (hit_periodic fun x z => ?_) slide
      (Or.inl rfl) fun x s => ?_
  · obtain ⟨b,h1,h2⟩ := layerIndex_translate hK h2K x z
    obtain ⟨c,rfl⟩ := hP
    refine ⟨2 * K * L' * c * (z 1 - z 0),?_⟩
    rw [h1,Int.add_mul_ediv_left _ _ two_ne_zero]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have h3 : ((period L L' K * c : ℕ) : ℤ) = 4 * K * L * L' * c := by
      unfold period
      push_cast
      ring
    rw [h3] at h2 ⊢
    have h4 : (2:ℤ) * (b * K - 4 * K * L * L' * c * z 0) =
        2 * (L * (2 * K * L' * c * (z 1 - z 0))) := by linear_combination -h2
    have h5 := mul_left_cancel₀ (two_ne_zero) h4
    linear_combination h5
  · rw [slide_index]
    simp [slide]
    ring

/-- A step in one of the first two directions keeps the layer away from its
last site. -/
theorem layerIndex_step (hK : 0 < K) {x : Site} (h : ¬(K : ℤ) ∣ x 0 + x 1 + 1) {k : Fin 3}
    (hk : k = 0 ∨ k = 1) : layerIndex K (x + axis k) = layerIndex K x := by
  rw [layerIndex,layerIndex,← div_succ hK h]
  congr 1
  rcases hk with rfl | rfl <;> simp <;> ring

theorem layerIndex_last (x : Site) : layerIndex K (x + axis 2) = layerIndex K x := by
  simp [layerIndex]

theorem jump_last (hL : 0 < L') (k : Fin 3) (hk : k = 0 ∨ k = 1) (x : Site) :
    jump (part L L' K k) (axis 2) x ≤ hit L' (x 2 + 1) := by
  refine jump_le_hit fun h => ?_
  have h2 : (x + axis 2) 2 = x 2 + 1 := by simp
  have h1 : (x + axis 2) 1 = x 1 := by simp
  have h0 : (x + axis 2) 0 = x 0 := by simp
  rcases hk with rfl | rfl
  · rw [part_zero,part_zero,layerIndex_last,h1,h2,square_succ hL h]
  · rw [part_one,part_one,layerIndex_last,h0,h2,square_succ hL h]

theorem jump_zero_zero (hK : 0 < K) (x : Site) :
    jump (part L L' K 0) (axis 0) x ≤ hit K (x 0 + x 1 + 1) := by
  refine jump_le_hit fun h => ?_
  have h2 : (x + axis 0) 2 = x 2 := by simp
  have h1 : (x + axis 0) 1 = x 1 := by simp
  rw [part_zero,part_zero,layerIndex_step hK h (Or.inl rfl),h1,h2]

theorem jump_zero_one (hK : 0 < K) (hL : 0 < L) (x : Site) :
    jump (part L L' K 0) (axis 1) x ≤
      hit K (x 0 + x 1 + 1) + hit L (x 1 + 1 - layerIndex K x / 2 * K) := by
  refine jump_le_hits fun h h' => ?_
  have h2 : (x + axis 1) 2 = x 2 := by simp
  have h1 : (x + axis 1) 1 = x 1 + 1 := by simp
  rw [part_zero,part_zero,layerIndex_step hK h (Or.inr rfl),h1,h2,
    show x 1 + 1 - layerIndex K x / 2 * K = x 1 - layerIndex K x / 2 * K + 1 by ring,
    square_succ hL (by rwa [show x 1 - layerIndex K x / 2 * K + 1 =
      x 1 + 1 - layerIndex K x / 2 * K by ring])]

theorem jump_one_zero (hK : 0 < K) (hL : 0 < L) (x : Site) :
    jump (part L L' K 1) (axis 0) x ≤
      hit K (x 0 + x 1 + 1) + hit L ((layerIndex K x / 2 + 1) * K - x 0) := by
  refine jump_le_hits fun h h' => ?_
  have h2 : (x + axis 0) 2 = x 2 := by simp
  have h1 : (x + axis 0) 0 = x 0 + 1 := by simp
  have h3 := square_succ hL (w := (layerIndex K x / 2 + 1) * K - (x 0 + 1))
    (by rwa [show (layerIndex K x / 2 + 1) * K - (x 0 + 1) + 1 =
      (layerIndex K x / 2 + 1) * K - x 0 by ring])
  rw [show (layerIndex K x / 2 + 1) * K - (x 0 + 1) + 1 =
      (layerIndex K x / 2 + 1) * K - x 0 by ring] at h3
  rw [part_one,part_one,layerIndex_step hK h (Or.inl rfl),h1,h2,h3]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
