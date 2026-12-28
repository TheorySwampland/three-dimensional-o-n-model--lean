module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Letter

/-!
# Decay of one bond against a magnetic word

Away from the mirror the overlap identity turns the normal bond into two
centered words. In the strip near the mirror a high difference of the bond
position transports this bound from one side.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional

open Filter QFTInfra.Foundation

variable {E D : Word → ℝ} {g q : ℝ} {P : Word}

/-- The normal bond at the origin against a translated word. -/
def normal (D : Word → ℝ) (P : Word) (x : Point 2) : ℝ := D (bondAt 0 0 + shift x P)

theorem front_shift {r : ℝ} (hr : ∀ a ∈ P, ‖a.2‖ ≤ r) {x : Point 2} (hx : r < x 0) :
    Front (shift x P) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
  have h := (abs_le.mp ((norm_le_pi_norm b.2 0).trans (hr b hb))).1
  change 0 < b.2 0 + x 0
  linarith only [h, hx]

theorem bond_separated {r : ℝ} (hP : Separated P) (hr : ∀ a ∈ P, ‖a.2‖ ≤ r) {x : Point 2}
    (hx : r < ‖x‖) (i : Fin 3) : Separated (bondAt i 0 + shift x P) := by
  refine separated_add.mpr ⟨separated_bondAt _ _, (separated_shift x).mpr hP, ?_⟩
  intro a ha b hb he
  rw [Multiset.mem_singleton.mp ha] at he
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hb
  have h : x = -c.2 := by
    have h₀ : (0 : Point 2) = c.2 + x := he
    exact (neg_eq_of_add_eq_zero_right h₀.symm).symm
  rw [h, norm_neg] at hx
  exact (hr c hc).not_gt hx

/-- The normal bond on the mirror is unchanged when its partner is reflected. -/
theorem normal_flip (h : Source E D g q) (hm : Magnetic P) {x : Point 2}
    (hs : Separated (bondAt 0 0 + shift x P)) :
    normal D (flip P) (mirror x) = normal D P x := by
  have hf := h.flip _ hs
  rw [flip_add_word, flip_bondAt, mirror_fixed rfl, flip_shift, normalSign_add, normalSign_bond,
    ite_eq_left rfl, (hm.shift x).sign, mul_one, neg_neg, one_mul] at hf
  exact hf

theorem front_bound (hE : Mean E) (h : Source E D g q) (hm : Magnetic P) (hP : Separated P)
    (he : Even (Multiset.card P)) (hn : E P ≠ 0) :
    ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (x : Point 2) (R d : ℝ), d₀ ≤ d → ‖x‖ ≤ R → d ≤ x 0 →
      |normal D P x| ≤ C * R ^ 2 * d ^ (-(2 + 2 * g)) := by
  obtain ⟨r, hr, hPr⟩ := exists_extent P
  obtain ⟨C, d₀, hC, hd₀, hb⟩ := h.three P (flip P) hm hm.flip hP (separated_flip.mpr hP) he
    (by rwa [card_flip])
  have hE₀ : 0 < |E P| := abs_pos.mpr hn
  refine ⟨C / |E P|, max d₀ (r + 1), by positivity, hd₀.trans (le_max_left _ _), ?_⟩
  intro x R d hd hx hx₀
  have h₁ : d₀ ≤ d := (le_max_left _ _).trans hd
  have h₂ : r + 1 ≤ d := (le_max_right _ _).trans hd
  have hrx : r < x 0 := by linarith only [h₂, hx₀]
  have hxn : x 0 ≤ ‖x‖ := (le_abs_self _).trans (norm_le_pi_norm x 0)
  have hs := bond_separated hP hPr (hrx.trans_le hxn) 0
  have hw := h.overlap_bond 0 (shift x P) rfl (hm.shift x) ((separated_shift x).mpr hP)
    (front_shift hPr hrx)
  have hdist : d ≤ dist x (mirror x) := by
    refine le_trans ?_ ((norm_le_pi_norm (x - mirror x) 0).trans_eq (dist_eq_norm _ _).symm)
    rw [Pi.sub_apply, mirror_zero_coord, sub_neg_eq_add, Real.norm_eq_abs]
    exact (by linarith only [hx₀, h₁, hd₀] : d ≤ x 0 + x 0).trans (le_abs_self _)
  have hbd := hb 0 0 x (mirror x) R d h₁ (by rw [norm_zero]; exact (norm_nonneg x).trans hx) hx
    (by rwa [mirror_norm]) (by rw [dist_zero_left]; exact hx₀.trans hxn)
    (by rw [dist_zero_left, mirror_norm]; exact hx₀.trans hxn) hdist
  rw [← flip_shift, hw, hE.flip P hm hP] at hbd
  have hf : D (bondAt 0 0 + flip (shift x P)) = normal D P x := by
    rw [flip_shift]
    exact normal_flip h hm hs
  rw [hf] at hbd
  change |0 - E P * normal D P x - E P * normal D P x| ≤ _ at hbd
  have hval : |0 - E P * normal D P x - E P * normal D P x| =
      2 * (|E P| * |normal D P x|) := by
    rw [show 0 - E P * normal D P x - E P * normal D P x = -(2 * (E P * normal D P x)) by ring,
      abs_neg, abs_mul, abs_mul, abs_two]
  rw [hval] at hbd
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hE₀, mul_comm]
  have hp : 0 ≤ |E P| * |normal D P x| := by positivity
  linarith only [hbd, hp]

/-- The same bound on both sides of the mirror. -/
theorem side_bound (hE : Mean E) (h : Source E D g q) (hm : Magnetic P) (hP : Separated P)
    (he : Even (Multiset.card P)) (hn : E P ≠ 0) :
    ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (x : Point 2) (R d : ℝ), d₀ ≤ d → ‖x‖ ≤ R → d ≤ |x 0| →
      |normal D P x| ≤ C * R ^ 2 * d ^ (-(2 + 2 * g)) := by
  obtain ⟨r, hr, hPr⟩ := exists_extent P
  obtain ⟨C, d₀, hC, hd₀, hb⟩ := front_bound hE h hm hP he hn
  obtain ⟨C', d₁, hC', hd₁, hb'⟩ := front_bound (P := flip P) hE h hm.flip
    (separated_flip.mpr hP) (by rwa [card_flip]) (by rwa [hE.flip P hm hP])
  refine ⟨C + C', max (max d₀ d₁) (r + 1), by positivity,
    hd₀.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro x R d hd hx hx₀
  have h₀ : d₀ ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have h₁ : d₁ ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  have h₂ : r + 1 ≤ d := (le_max_right _ _).trans hd
  have hdp : 0 < d := lt_of_lt_of_le (by linarith only [hr]) h₂
  rcases le_total 0 (x 0) with hp | hp
  · rw [abs_of_nonneg hp] at hx₀
    refine (hb x R d h₀ hx hx₀).trans ?_
    gcongr
    linarith only [hC'.le]
  · rw [abs_of_nonpos hp] at hx₀
    have hxn : -(x 0) ≤ ‖x‖ := (neg_le_abs _).trans (norm_le_pi_norm x 0)
    have hs := bond_separated hP hPr (by linarith only [h₂, hx₀, hxn] : r < ‖x‖) 0
    rw [← normal_flip h hm hs]
    refine (hb' (mirror x) R d h₁ (by rwa [mirror_norm]) (by rwa [mirror_zero_coord])).trans ?_
    gcongr
    linarith only [hC.le]

/-- Every bond loses the power of one centered word. -/
theorem bond_decay (h : Source E D g q) (hm : Magnetic P) (hP : Separated P)
    (he : Even (Multiset.card P)) :
    ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (i : Fin 3) (z : Point 2), d₀ ≤ ‖z‖ →
      |D (bondAt i z + P)| ≤ C * ‖z‖ ^ (-g) := by
  obtain ⟨C, d₀, hC, hd₀, hb⟩ := h.bond_difference P hm hP he 0
  refine ⟨C, d₀, hC, hd₀, fun i z hz => ?_⟩
  have hp : 0 < ‖z‖ := by linarith only [hz, hd₀]
  have hh := hb i z 0 0 ‖z‖ ‖z‖ hz le_rfl (by rw [norm_zero]; exact hp.le)
    (by rw [dist_zero_right]) (by simp [hp.le])
  simp only [difference, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.choose_self, Nat.cast_one, mul_one, one_mul, Nat.cast_zero, zero_smul, add_zero,
    shift_zero] at hh
  refine hh.trans_eq ?_
  rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add hp]
  congr 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional
end
