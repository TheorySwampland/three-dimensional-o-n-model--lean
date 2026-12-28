module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Setup

/-! Resolving both endpoints first gives the same three ratios for
a moving intermediate radius and for its fixed test at radius one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Filter
open Weak (End)

theorem outside_ne (C D : End) (A B : Option End) : (outside C D A B).NeBot :=
  Weak.product_neBot (Weak.join (path A) (path B)) (Weak.join C.path D.path)

private theorem ratios (C D B : End) (A : Option End) :
    Ratios (outside C D A (some B)) (fun x => x.2.1) (fun x => x.1.1⁻¹)
      (fun x => x.1.2⁻¹) (fun x => x.2.2⁻¹)
      (A.elim C (·.times C)) (A.elim B (·.ratio B)) (B.ratio D) where
  pos := by
    have ha : ∀ᶠ a in (path A : Filter ℝ), 0 < a := by
      cases A with
      | none => exact (one_pos : (0 : ℝ) < 1)
      | some A => exact A.pos
    change ∀ᶠ a in (path A : Filter ℝ), ∀ᶠ b in B.F, ∀ᶠ c in C.F, ∀ᶠ d in D.F,
      0 < c ∧ 0 < a⁻¹ ∧ 0 < b⁻¹ ∧ 0 < d⁻¹
    exact ha.mono fun _ h => B.pos.mono fun _ hb => C.pos.mono fun _ hc =>
      D.pos.mono fun _ hd => ⟨hc, inv_pos.mpr h, inv_pos.mpr hb, inv_pos.mpr hd⟩
  left := by
    refine tendsto_iff_forall_eventually_mem.mpr fun E hE => ?_
    have ha : ∀ᶠ a in (path A : Filter ℝ), ∀ᶠ c in C.F, a * c ∈ E := by
      cases A with
      | none =>
        change ∀ᶠ c in C.F, 1 * c ∈ E
        simp only [one_mul]
        exact hE
      | some A => exact hE
    change ∀ᶠ a in (path A : Filter ℝ), ∀ᶠ _ in B.F, ∀ᶠ c in C.F, ∀ᶠ _ in D.F, c / a⁻¹ ∈ E
    exact ha.mono fun a h => Eventually.of_forall fun _ => h.mono fun c hc =>
      Eventually.of_forall fun _ => by rwa [div_inv_eq_mul, mul_comm]
  middle := by
    refine tendsto_iff_forall_eventually_mem.mpr fun E hE => ?_
    have ha : ∀ᶠ a in (path A : Filter ℝ), ∀ᶠ b in B.F, b / a ∈ E := by
      cases A with
      | none =>
        change ∀ᶠ b in B.F, b / 1 ∈ E
        simp only [div_one]
        exact hE
      | some A => exact hE
    change ∀ᶠ a in (path A : Filter ℝ), ∀ᶠ b in B.F, ∀ᶠ _ in C.F, ∀ᶠ _ in D.F, a⁻¹ / b⁻¹ ∈ E
    simp only [inv_div_inv]
    exact ha.mono fun _ h => h.mono fun _ hb =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => hb
  right := by
    refine tendsto_iff_forall_eventually_mem.mpr fun E hE => ?_
    change ∀ᶠ b in B.F, ∀ᶠ d in D.F, d / b ∈ E at hE
    change ∀ᶠ _ in (path A : Filter ℝ), ∀ᶠ b in B.F, ∀ᶠ _ in C.F, ∀ᶠ d in D.F, b⁻¹ / d⁻¹ ∈ E
    simp only [inv_div_inv]
    exact Eventually.of_forall fun _ => hE.mono fun _ h => Eventually.of_forall fun _ => h

theorem outside_ratios (C D A B : End) :
    Ratios (outside C D (some A) (some B)) (fun x => x.2.1) (fun x => x.1.1⁻¹)
      (fun x => x.1.2⁻¹) (fun x => x.2.2⁻¹) (A.times C) (A.ratio B) (B.ratio D) :=
  ratios C D B (some A)

theorem test_ratios (C D B : End) :
    Ratios (outside C D none (some B)) (fun x => x.2.1) (fun x => x.1.1⁻¹)
      (fun x => x.1.2⁻¹) (fun x => x.2.2⁻¹) C B (B.ratio D) :=
  ratios C D B none

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle
