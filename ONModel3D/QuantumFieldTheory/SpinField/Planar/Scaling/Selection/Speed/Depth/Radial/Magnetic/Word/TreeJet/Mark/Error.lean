module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Mark.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Trial.Allowance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Absorb all absolute errors at once. Only the exponent of the size charge depends on the degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Real Network
namespace Mark
variable {κ : Type} [Fintype κ] {F : Flow.Frame κ} {t : F.Tone}
    {k n j L : ℕ} {η H c K V V₀ B β M σ Z A D : ℝ}

def size (L : ℕ) (B A D : ℝ) :=
  (|A|+|D|)+(1+|B|)*(1+(Cut.Wall.size L:ℝ))

omit [Fintype κ] in
theorem flat {R : ℝ} (hB : 1 ≤ B) (hn : n ≤ full L (Contact.form t))
    (ht : size L B A D ≤ R) (c : ℝ) (j : ℕ) :
    exp (-c*j)*B^n*(A+n*D) ≤ loss R c (F.size t) j := by
  have hn' := (Nat.cast_le (α := ℝ)).mpr hn |>.trans (full_le L t)
  have hu : 1 ≤ F.size t := Flow.expense_nonneg _ _
  have hb : B^n ≤ exp ((n:ℝ)*|B|) := by
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans hB)
      ((le_abs_self _).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))) _
  have ha : A+n*D ≤ exp (|A|+|D|)*exp n := by
    have h₁ : |A|+|D| ≤ exp (|A|+|D|) :=
      (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    refine le_trans ?_ (mul_le_mul h₁ (add_one_le_exp _) (by positivity) (exp_pos _).le)
    linarith only [le_abs_self A,abs_nonneg D,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg A),
      mul_le_mul_of_nonneg_left (le_abs_self D) (Nat.cast_nonneg (α := ℝ) n)]
  have he := (mul_le_mul_of_nonneg_left ha
    (mul_nonneg (exp_pos (-c*j)).le (pow_nonneg (zero_le_one.trans hB) _))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (exp_pos (-c*j)).le)
      (by positivity))
  refine he.trans ?_
  rw [loss,← exp_add,← exp_add,← exp_add,exp_le_exp]
  unfold size at ht
  linarith only [mul_le_mul_of_nonneg_right ht (F.size_nonneg t),
      mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 1+|B|),
      le_mul_of_one_le_right (show 0 ≤ |A|+|D| by positivity) hu]

structure Error (κ : Type) [Fintype κ] (k m : ℕ) (η H K V V₀ B β M σ Z R : ℝ) : Prop where
  first : ∀ n ≤ m, (1+β)*(M*(Scalar.entrance κ M*allowance η H K V B n)) ≤ R
  later : ∀ n ≤ m, (1+β)*(((k:ℝ)+1)*(σ*(Z*η)*B^n)+
    M*(Scalar.price κ M * allowance η H K V B n)) ≤ R
  branch : η*(V₀*B^m) + η*m*B^m ≤ R
  reading : η*B^m ≤ R

theorem error (L k : ℕ) (H K V V₀ β M σ Z : ℝ) (hB : 1 ≤ B) :
    ∃ R : ℝ, ∀ (F : Flow.Frame κ) (t : F.Tone) (c : ℝ) (j : ℕ),
      Error κ k (full L (Contact.form t)) (exp (-c*j)) H K V V₀ B β M σ Z
        (loss R c (F.size t) j) := by
  let u := (1+β)*M*Scalar.entrance κ M
  let v := (1+β)*M*Scalar.price κ M
  let w := (1+β)*((k:ℝ)+1)*σ*Z
  let a := size L B (u*(1+V+H*K)) (u*(H*K))
  let b := size L B (w+v*(1+V+H*K)) (v*(H*K))
  let d := size L B V₀ 1
  let e := size L B 1 0
  refine ⟨max (max a b) (max d e),fun F t c j => ⟨fun n hn => ?_,fun n hn => ?_,?_,?_⟩⟩
  · refine le_trans ?_ (flat hB hn ((le_max_left a b).trans (le_max_left ..)) c j)
    unfold u allowance
    exact le_of_eq (by ring)
  · refine le_trans ?_ (flat hB hn ((le_max_right a b).trans (le_max_left ..)) c j)
    unfold v w allowance
    exact le_of_eq (by ring)
  · refine le_trans ?_ (flat hB (t := t) le_rfl ((le_max_left d e).trans (le_max_right ..)) c j)
    exact le_of_eq (by ring)
  · refine le_trans ?_ (flat hB (t := t) le_rfl ((le_max_right d e).trans (le_max_right ..)) c j)
    exact le_of_eq (by ring)

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
