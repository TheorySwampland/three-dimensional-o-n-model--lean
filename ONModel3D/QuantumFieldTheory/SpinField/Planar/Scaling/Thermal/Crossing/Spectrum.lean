module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Definition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Pairing the four-point functional with the full radial measures.
An atom is only singled out for the unit vacuum. The remaining three
measures need not be discrete. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open MeasureTheory Filter

/-- Joint energy and spin measures, including radial decay at the
crossing point, with the unit vacuum removed from the singlet. -/
abbrev Spectrum := Sector → Measure (ℝ × ℕ)

namespace Spectrum

/-- The mixed derivative for a nonvacuum mode. The three signs do not
enter this expression. -/
def mode (Δ : ℝ) (a b : ℕ) (x : ℝ × ℕ) : ℝ :=
  block ⟨a, b, 1, 0, 0⟩ Δ x.1 x.2

/-- Restore the unit vacuum before forming the three crossing relations. -/
def reading (ν : Spectrum) (Δ : ℝ) (a b : ℕ) (g : Sector) : ℝ :=
  (if g = .singlet then mode Δ a b (0, 0) else 0) +
    ∫ x, mode Δ a b x ∂ν g

/-- Interchange parity, the scalar floor and the nonzero-spin bound.
No lower bound specific to the first singlet is imposed. -/
def Supported (ν : Spectrum) : Prop :=
  ∀ g, ∀ᵐ x ∂ν g, x.2 % 2 = g.parity ∧ (x.2 : ℝ) + 1 ≤ x.1

/-- The two even combinations are `S+A` and `S-A+T`, the odd one is
`S-A-T`. Their derivatives of the opposite parity vanish at the origin. -/
structure Crosses (ν : Spectrum) (Δ : ℝ) : Prop where
  integrable : ∀ a b, b ≤ a → a + b ≤ 11 → ∀ g, Integrable (mode Δ a b) (ν g)
  evenOrder : ∀ a b, b ≤ a → a + b ≤ 11 → (a + b) % 2 = 0 →
    reading ν Δ a b .singlet - reading ν Δ a b .odd - reading ν Δ a b .charged = 0
  oddOrder : ∀ a b, b ≤ a → a + b ≤ 11 → (a + b) % 2 ≠ 0 →
    reading ν Δ a b .singlet + reading ν Δ a b .odd = 0 ∧
    reading ν Δ a b .singlet - reading ν Δ a b .odd + reading ν Δ a b .charged = 0

variable {ν : Spectrum} {Δ : ℝ} {c : List (ℤ × Row)} {hi d : ℕ}

theorem Crosses.row (h : Crosses ν Δ) {r : Row} (hr : r.Admissible) :
    (r.s : ℝ) * reading ν Δ r.a r.b .singlet + (r.o : ℝ) * reading ν Δ r.a r.b .odd +
      (r.t : ℝ) * reading ν Δ r.a r.b .charged = 0 := by
  obtain ⟨hab, hn, hs, hsign⟩ := hr
  split at hsign
  · rename_i hp
    obtain ⟨ho, ht⟩ := hsign
    simpa [hs, ho, ht, sub_eq_add_neg] using h.evenOrder r.a r.b hab hn hp
  · rename_i hp
    obtain ⟨h₁, h₂⟩ := h.oddOrder r.a r.b hab hn hp
    rcases hsign with ⟨ho, ht⟩ | ⟨ho, ht⟩
    · simpa [hs, ho, ht] using h₁
    · simpa [hs, ho, ht, sub_eq_add_neg] using h₂

/-- Nonvacuum contribution from one whole channel. -/
def pair (ν : Spectrum) (c : List (ℤ × Row)) (Δ : ℝ) (g : Sector) : ℝ :=
  ∫ x, combine c g Δ x.1 x.2 ∂ν g

theorem Crosses.integrable_combine (h : Crosses ν Δ) (hc : ∀ p ∈ c, p.2.Admissible)
    (g : Sector) : Integrable (fun x => combine c g Δ x.1 x.2) (ν g) := by
  induction c with
  | nil => simp [combine]
  | cons p c ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp hc
    exact ((h.integrable _ _ hp.1 hp.2.1 g).const_mul
      ((p.1 : ℝ) * (p.2.sign g : ℝ))).add (ih ht)

theorem Crosses.pair_cons (h : Crosses ν Δ) (p : ℤ × Row)
    (hp : p.2.Admissible) (hc : ∀ q ∈ c, q.2.Admissible) (g : Sector) :
    pair ν (p :: c) Δ g =
      (p.1 : ℝ) * (p.2.sign g : ℝ) * (∫ x, mode Δ p.2.a p.2.b x ∂ν g) +
        pair ν c Δ g := by
  unfold pair
  change (∫ x, (p.1 : ℝ) * (p.2.sign g : ℝ) * mode Δ p.2.a p.2.b x +
    combine c g Δ x.1 x.2 ∂ν g) = _
  rw [integral_add ((h.integrable _ _ hp.1 hp.2.1 g).const_mul _)
    (h.integrable_combine hc g), integral_const_mul]

/-- Every admissible integer functional gives zero, with the vacuum
kept separate from the three integrals. -/
theorem Crosses.pair_eq_zero (h : Crosses ν Δ) (hc : ∀ p ∈ c, p.2.Admissible) :
    combine c .singlet Δ 0 0 + pair ν c Δ .singlet + pair ν c Δ .odd +
      pair ν c Δ .charged = 0 := by
  induction c with
  | nil => simp [combine, pair]
  | cons p c ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp hc
    rw [h.pair_cons p hp ht, h.pair_cons p hp ht, h.pair_cons p hp ht]
    have hr := h.row hp
    simp only [reading, ite_true, reduceCtorEq, ite_false, zero_add] at hr
    change (↑p.1 * ↑p.2.s * mode Δ p.2.a p.2.b (0, 0) + combine c .singlet Δ 0 0) +
      _ + _ + _ = 0
    simp only [Row.sign]
    linear_combination ih ht + (p.1 : ℝ) * hr

/-- The scalar band below the proposed gap has positive spectral mass.
This test also works at the endpoints of the dimension interval. -/
theorem Crosses.scalar_mass (h : Crosses ν Δ) (hs : Supported ν)
    (hv : Valid c hi d) (hl : 1 / 2 ≤ Δ) (hu : Δ ≤ (hi : ℝ) / 20) :
    0 < ν .singlet {x | x.2 = 0 ∧ x.1 < (d : ℝ) / 20} := by
  by_contra! hzero
  have hgap : ∀ᵐ x ∂ν .singlet, ¬(x.2 = 0 ∧ x.1 < (d : ℝ) / 20) := by
    simpa only [ae_iff, not_not] using nonpos_iff_eq_zero.mp hzero
  have hn (g : Sector) : 0 ≤ pair ν c Δ g := by
    apply integral_nonneg_of_ae
    have hg : ∀ᵐ x ∂ν g, x.2 = 0 → g = .singlet → (d : ℝ) / 20 ≤ x.1 := by
      by_cases he : g = .singlet
      · subst g
        exact hgap.mono fun _ hnot hz _ => le_of_not_gt fun he => hnot ⟨hz, he⟩
      · exact Eventually.of_forall fun _ _ eq => (he eq).elim
    filter_upwards [hs g, hg] with x hx hgapx
    refine hv.nonneg g Δ x.1 x.2 hl hu hx.1 ?_
    unfold floorEnergy
    split
    · rename_i h0
      exact hgapx h0.1 h0.2
    · exact hx.2
  exact (ne_of_gt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (hv.vacuum Δ hl hu) (hn .singlet)) (hn .odd))
      (hn .charged))) (h.pair_eq_zero hv.admissible)

/-- An almost-everywhere lower bound for the singlet scalar energies must
lie strictly below any threshold separated by the functional. -/
theorem Crosses.lt_cut (h : Crosses ν Δ) (hs : Supported ν)
    (hv : Valid c hi d) (hl : 1 / 2 ≤ Δ) (hu : Δ ≤ (hi : ℝ) / 20)
    {e : ℝ} (he : ∀ᵐ x ∂ν .singlet, x.2 = 0 → e ≤ x.1) : e < (d : ℝ) / 20 := by
  by_contra! hle
  have hz : ∀ᵐ x ∂ν .singlet, ¬(x.2 = 0 ∧ x.1 < (d : ℝ) / 20) :=
    he.mono fun _ hx hbad => hbad.2.not_ge (hle.trans (hx hbad.1))
  apply (h.scalar_mass hs hv hl hu).ne'
  simpa only [ae_iff, not_not] using hz

end Spectrum

/-- Select the first dimension interval with a high enough endpoint.
The last threshold also gives the independent bound `11/4`. -/
theorem select {Δ : ℝ} (hl : 1 / 2 < Δ) (hu : Δ ≤ 3 / 4) :
    ∃ i : Fin 5, Δ ≤ (upper i : ℝ) / 20 ∧
      (cut i : ℝ) / 20 ≤ min (4 * Δ) (11 / 4) := by
  by_cases h₁ : Δ ≤ 11 / 20
  · exact ⟨0, by norm_num [upper, cut, le_min_iff]; constructor <;> linarith⟩
  by_cases h₂ : Δ ≤ 12 / 20
  · exact ⟨1, by norm_num [upper, cut, le_min_iff]; constructor <;> linarith⟩
  by_cases h₃ : Δ ≤ 13 / 20
  · exact ⟨2, by norm_num [upper, cut, le_min_iff]; constructor <;> linarith⟩
  by_cases h₄ : Δ ≤ 14 / 20
  · exact ⟨3, by norm_num [upper, cut, le_min_iff]; constructor <;> linarith⟩
  exact ⟨4, by norm_num [upper, cut, le_min_iff]; constructor <;> linarith⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
