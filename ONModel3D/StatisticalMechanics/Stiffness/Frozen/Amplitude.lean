module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Signal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Bad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Boxes which contain a small amplitude. If small amplitudes occur
independently up to a constant, then in every candidate family most boxes
have amplitudes bounded below, except on an event of small probability,
continuity/scalar-variance/projection.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical
open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Scalar (cells Separated spreadCount spreadCount_pos badRate badRate_cancel)

variable {A : Type*} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
  {a : A → Site → ℝ} {r k : ℕ} {δ ε : ℝ}

/-- Small amplitudes at distinct sites have the product rate `ε`. -/
def IsSparse (P : Measure A) (a : A → Site → ℝ) (δ ε : ℝ) : Prop :=
  ∀ I : Finset Site, P.real {ω | ∀ x ∈ I, a ω x < δ} ≤ ε ^ I.card

/-- A family has at least half its boxes with a small amplitude. -/
def Weak (a : A → Site → ℝ) (r k : ℕ) (δ : ℝ) (F : Finset (Finset Site)) : Set A :=
  {ω | ∃ C ∈ F, ∃ B ⊆ C, k ≤ 2*B.card ∧ ∀ c ∈ B, ∃ x ∈ move c (box r), a ω x < δ}

theorem weak_box_le (hs : IsSparse P a δ ε) {B : Finset Site} (hB : Separated r B) :
    P.real {ω | ∀ c ∈ B, ∃ x ∈ move c (box r), a ω x < δ} ≤
      (((2*r+1)^3 : ℕ) * ε) ^ B.card := by
  let I (f : ↥B → ↥(box r)) : Finset Site := Finset.univ.image fun c => c.val + (f c).val
  have hI (f : ↥B → ↥(box r)) : (I f).card = B.card := by
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_coe]
    intro c d h
    by_contra hcd
    refine Finset.disjoint_left.mp (hB c.property d.property fun he => hcd (Subtype.ext he))
      ((mem_move c.val _).mpr (f c).property) ?_
    change c.val + (f c).val ∈ move d.val (box r)
    dsimp only at h
    rw [h]
    exact (mem_move d.val _).mpr (f d).property
  have hsub : {ω | ∀ c ∈ B, ∃ x ∈ move c (box r), a ω x < δ} ⊆
      ⋃ f ∈ (Finset.univ : Finset (↥B → ↥(box r))), {ω | ∀ x ∈ I f, a ω x < δ} := by
    intro ω hω
    have h (c : ↥B) : ∃ z : ↥(box r), a ω (c.val + z.val) < δ := by
      obtain ⟨x, hx, hl⟩ := hω c.val c.property
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨⟨z, hz⟩, hl⟩
    choose f hf using h
    simp only [Set.mem_iUnion]
    refine ⟨f, Finset.mem_univ _, fun x hx => ?_⟩
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact hf c
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (ε ^ B.card) fun f _ => (hs (I f)).trans_eq (by rw [hI])).trans_eq
      ?_))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Pressure.box_card,
    nsmul_eq_mul, mul_pow, Nat.cast_pow]

/-- The rate of small amplitudes needed at boxes of radius `r`. -/
def sparseRate (r : ℕ) : ℝ := Real.exp (-(2 * badRate)) / ((2*r+1)^3 : ℕ)

theorem sparseRate_pos (r : ℕ) : 0 < sparseRate r :=
  div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (by positivity))

theorem weak_le (hs : IsSparse P a δ (sparseRate r)) {F : Finset (Finset Site)}
    (hcard : F.card ≤ spreadCount^k) (hgood : ∀ C ∈ F, C.card = k ∧ Separated r C) :
    P.real (Weak a r k δ F) ≤ Real.exp (-(k:ℝ)) := by
  let G (C : Finset Site) := C.powerset.filter fun B => k ≤ 2*B.card
  have hsub : Weak a r k δ F ⊆ ⋃ C ∈ F, ⋃ B ∈ G C,
      {ω | ∀ c ∈ B, ∃ x ∈ move c (box r), a ω x < δ} := by
    rintro ω ⟨C, hC, B, hB, hk, h⟩
    simp only [Set.mem_iUnion]
    exact ⟨C, hC, B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, hk⟩, h⟩
  have hone (C) (hC : C ∈ F) (B) (hB : B ∈ G C) :
      P.real {ω | ∀ c ∈ B, ∃ x ∈ move c (box r), a ω x < δ} ≤ Real.exp (-badRate * k) := by
    obtain ⟨hBC, hk⟩ := Finset.mem_filter.mp hB
    have hBC := Finset.mem_powerset.mp hBC
    refine (weak_box_le hs fun c hc d hd h =>
      (hgood C hC).2 (hBC hc) (hBC hd) h).trans ?_
    have hr : (0:ℝ) < ((2*r+1)^3 : ℕ) := Nat.cast_pos.mpr (by positivity)
    rw [sparseRate, mul_div_cancel₀ _ hr.ne', ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have hk' : (k:ℝ) ≤ 2 * B.card := by exact_mod_cast hk
    linarith only [mul_le_mul_of_nonneg_left hk' Scalar.badRate_pos.le]
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ ((2:ℝ)^k * Real.exp (-badRate * k)) fun C hC => ?_).trans ?_))
  · refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ (hone C hC)).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have : (G C).card ≤ 2^k := (Finset.card_filter_le _ _).trans_eq
      ((Finset.card_powerset C).trans (by rw [(hgood C hC).1]))
    exact_mod_cast this
  · rw [← badRate_cancel, nsmul_eq_mul, ← mul_assoc, mul_pow, mul_comm (F.card:ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard)
      (by positivity)) (Real.exp_pos _).le

/-- The sum of the expected overlaps over all large subfamilies. -/
theorem family_overlap_le {O : Finset Site → ℝ} {c ε : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hrc : badRate * Scalar.spreadEnergy ≤ c * (r:ℝ)) (hk : 0 < k) (hε : 0 ≤ ε)
    {F : Finset (Finset Site)} (hcard : F.card ≤ spreadCount^k)
    (hgood : ∀ C ∈ F, C.card = k ∧ Separated r C ∧ ∀ S ⊆ C, ∀ u ∈ cells r S,
      (∑ v ∈ cells r S, (1 + dist u v)⁻¹) ≤ Scalar.spreadEnergy * (r:ℝ)^2)
    (hO : ∀ C ∈ F, ∀ S ∈ C.powerset.filter (fun S => k ≤ 4*S.card), O (cells r S) ≤
      2 * Real.exp (-c * ((cells r S).card:ℝ)^2 / rows (cells r S)) + ε) :
    (∑ C ∈ F, ∑ S ∈ C.powerset.filter (fun S => k ≤ 4*S.card), 2 * O (cells r S)) ≤
      4 * Real.exp (-(k:ℝ)) + 2 * (2 * (spreadCount:ℝ))^k * ε := by
  have hone (C) (hC : C ∈ F) (S) (hS : S ∈ C.powerset.filter (fun S => k ≤ 4*S.card)) :
      2 * O (cells r S) ≤ 4 * Real.exp (-badRate * k) + 2*ε := by
    obtain ⟨hs, hk'⟩ := Finset.mem_filter.mp hS
    have hs := Finset.mem_powerset.mp hs
    obtain ⟨_, hsep, hrow⟩ := hgood C hC
    have hu : k * r^3 ≤ (cells r S).card := by
      rw [Scalar.cells_card fun c hc d hd h => hsep (hs hc) (hs hd) h]
      calc
        _ ≤ 4*S.card * r^3 := Nat.mul_le_mul_right _ hk'
        _ = S.card * (4*r^3) := by ring
        _ ≤ S.card * ((2*r+1)^3) := by
          apply Nat.mul_le_mul_left
          refine (Nat.mul_le_mul_right (r^3) (show 4 ≤ 2^3 by decide)).trans ?_
          rw [← mul_pow]
          exact Nat.pow_le_pow_left (Nat.le_succ _) _
    have hb := Scalar.bad_exponent_le hc hr hrc hk _ hu (hrow S hs)
    have := hO C hC S hS
    have he := Real.exp_le_exp.mpr hb
    unfold rows at this
    linarith only [this, he]
  have hpos : 0 ≤ 4 * Real.exp (-badRate * k) + 2*ε := by positivity
  refine (Finset.sum_le_card_nsmul _ _ ((2:ℝ)^k * (4 * Real.exp (-badRate * k) + 2*ε))
    fun C hC => ?_).trans ?_
  · refine (Finset.sum_le_card_nsmul _ _ _ (hone C hC)).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hpos
    have : (C.powerset.filter fun S => k ≤ 4*S.card).card ≤ 2^k :=
      (Finset.card_filter_le _ _).trans_eq ((Finset.card_powerset C).trans (by rw [(hgood C hC).1]))
    exact_mod_cast this
  · rw [← badRate_cancel, nsmul_eq_mul]
    have h : (F.card:ℝ) ≤ (spreadCount:ℝ)^k := by exact_mod_cast hcard
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
    rw [mul_pow]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
