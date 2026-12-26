module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Segment.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear

/-! Along a positive source segment, every nonconstant contribution
has at least one factor of the segment parameter. A simultaneous bound
on the value and the increment keeps that factor when either sign of
the magnetic word is expanded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical (RealTest)
open Collision Pencil
open List (replicate)

private def Controlled (t : ℝ) (F : ℝ → ℂ) : Prop :=
  ‖F t‖ ≤ (F 1).re ∧ ‖F t - F 0‖ ≤ t * (F 1).re

private theorem controlled_step {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {F G H : ℝ → ℂ}
    (hf : Controlled t F) (hg : Controlled t G)
    (he : ∀ s, H s = F s + (s : ℂ) * G s) : Controlled t H := by
  have h : ‖(t : ℂ) * G t‖ ≤ t * (G 1).re := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hg.1 ht
  simp only [Controlled, he, Complex.ofReal_one, one_mul, Complex.add_re,
    Complex.ofReal_zero, zero_mul, add_zero]
  constructor
  · exact (norm_add_le _ _).trans (add_le_add hf.1 (h.trans
      (mul_le_of_le_one_left ((norm_nonneg _).trans hg.1) ht')))
  · rw [add_sub_right_comm, mul_add]
    exact (norm_add_le _ _).trans (add_le_add hf.2 h)

private noncomputable def block (a b : Label) (j : ℕ) (P : List Label) (s : ℝ) :=
  replicate j (a.val + s • b.val) ++ P.map Subtype.val

variable {μ : FieldLaw 2} {A B : Source} {f : RealTest} {t : ℝ}

private theorem block_control (hm : RegularLaw μ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (a b c d : Label) (j l : ℕ) (P N : List Label) :
    Controlled t (fun s => moment μ (block a b j P s) (block c d l N s)) := by
  induction j generalizing P with
  | zero =>
    induction l generalizing N with
    | zero =>
      refine ⟨(hm.stable.norm_eq P N).le, ?_⟩
      change ‖table μ P N - table μ P N‖ ≤ t * (table μ P N).re
      rw [sub_self, norm_zero]
      exact mul_nonneg ht (hm.stable.nonneg P N)
    | succ l ih =>
      refine controlled_step ht ht' (ih (c :: N)) (ih (d :: N)) ?_
      intro s
      simp only [block, List.map_cons, List.replicate_succ, List.cons_append]
      rw [moment_add_right hm.products, moment_smul_right,
        moment_perm_right μ List.perm_middle, moment_perm_right μ List.perm_middle]
  | succ j ih =>
    refine controlled_step ht ht' (ih (a :: P)) (ih (b :: P)) ?_
    intro s
    simp only [block, List.map_cons, List.replicate_succ, List.cons_append]
    rw [moment_add_left hm.products, moment_smul_left,
      moment_perm_left μ List.perm_middle, moment_perm_left μ List.perm_middle]

private theorem word_control (hm : RegularLaw μ) (ha : Valid A) (hb : Valid B)
    (hf : Window f) (ht : 0 ≤ t) (ht' : t ≤ 1) (j k : ℕ) :
    ‖word μ (A+t • B) f j k‖ ≤ (word μ (A+B) f j k).re ∧
    ‖word μ (A+t • B) f j k - word μ A f j k‖ ≤ t * (word μ (A+B) f j k).re := by
  simpa only [Controlled, word, block, List.map_replicate, List.map_nil, List.append_nil,
    Pi.add_apply, Pi.smul_apply, zero_smul, add_zero, one_smul] using
    block_control hm ht ht' ⟨A 0,ha 0⟩ ⟨B 0,hb 0⟩ ⟨A 1,ha 1⟩ ⟨B 1,hb 1⟩
      j (j+k) (replicate k ⟨f,hf⟩) []

theorem coeff_mono (hm : RegularLaw μ) (ha : Valid A) (hb : Valid B) (hf : Window f) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (j k : ℕ) :
    ‖coeff μ (A+t • B) f j k‖ ≤ ‖coeff μ (A+B) f j k‖ := by
  rw [norm_coeff, norm_coeff]
  exact div_le_div_of_nonneg_right
    ((word_control hm ha hb hf ht ht' j k).1.trans (Complex.re_le_norm _)) (by positivity)

theorem coeff_segment (hm : RegularLaw μ) (ha : Valid A) (hb : Valid B) (hf : Window f) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (j k : ℕ) :
    ‖coeff μ (A+t • B) f j k - coeff μ A f j k‖ ≤ t * ‖coeff μ (A+B) f j k‖ := by
  simp only [coeff, ← sub_div, norm_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((word_control hm ha hb hf ht ht' j k).2.trans
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) ht)) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
