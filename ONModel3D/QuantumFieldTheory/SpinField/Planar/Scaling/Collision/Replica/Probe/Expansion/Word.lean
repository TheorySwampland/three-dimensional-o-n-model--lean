module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Expansion.Basic

/-! The product of the real parts of two words averages the two
relative orientations. This identity also holds in the presence of
any further continuous real insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram

variable {I E : Type}

theorem word_mul {J : Type} (f : J → ℂ) (P N A B : List J) :
    word f P N * word f A B =
      (word f (A ++ P) (B ++ N) + word f (B ++ P) (A ++ N)) / 2 := by
  simp only [word, List.map_append, List.prod_append, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem single_eq_word (i : I) :
    single i = fun s => word (spin s) [(true,i)] [(false,i)] := by
  funext s
  simp only [single, overlap, XY.re, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    spin, mul_one, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← div_eq_mul_inv]
  ring

variable [Fintype I] [Fintype E] (g : Graph I E)
    (v : I → ℝ) (P N A B : List (Bool × I))

theorem insert_word_mul {F : Sample I → ℝ} (hF : Continuous F) :
    insert g v P N (fun s => word (spin s) A B * F s) =
      (insert g v (A ++ P) (B ++ N) F + insert g v (B ++ P) (A ++ N) F) / 2 := by
  have hc (U V : List (Bool × I)) :
      Continuous fun s => word (spin s) U V * tilt v s * F s :=
    ((continuous_word continuous_spin U V).mul (continuous_tilt v)).mul hF
  rw [insert, insert, insert, ← mean_add g (hc _ _) (hc _ _), div_eq_mul_inv, ← mean_mul_const]
  refine congrArg (mean g) (funext fun s => ?_)
  calc
    _ = word (spin s) P N * word (spin s) A B * (tilt v s * F s) := by ac_rfl
    _ = _ := by rw [word_mul]; ring

theorem insert_word :
    insert g v P N (fun s => word (spin s) A B) =
      (physical g v (A ++ P) (B ++ N) + physical g v (B ++ P) (A ++ N)) / 2 := by
  simpa only [Pi.one_apply, mul_one, insert_one] using
    insert_word_mul g v P N A B (F := 1) continuous_const

theorem insert_single (i : I) : insert g v P N (single i) =
    (physical g v ((true,i)::P) ((false,i)::N) +
      physical g v ((false,i)::P) ((true,i)::N)) / 2 := by
  rw [single_eq_word, insert_word]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe
