module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Higher.Average

/-! Real linearity of each magnetic insertion. Permutations within
one sign and conjugation after exchanging the two signs hold for any
law, even before assuming integrability. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical MeasureTheory

variable {μ : FieldLaw 2}

theorem moment_swap (μ : FieldLaw 2) (P N : List RealTest) :
    moment μ P N = starRingEnd ℂ (moment μ N P) := by
  rw [moment,moment,← integral_conj]
  apply integral_congr_ae
  filter_upwards with ω
  rw [map_mul,starRingEnd_apply,starRingEnd_apply,starRingEnd_apply,star_star,mul_comm]

theorem moment_re_comm (μ : FieldLaw 2) (P N : List RealTest) :
    (moment μ P N).re = (moment μ N P).re := by
  rw [moment_swap,Complex.conj_re]

theorem moment_perm_left (μ : FieldLaw 2) {P Q : List RealTest}
    (hp : P.Perm Q) (N : List RealTest) : moment μ P N = moment μ Q N := by
  unfold moment
  apply integral_congr_ae
  filter_upwards with ω
  rw [(hp.map (magnetic ω)).prod_eq]

theorem moment_perm_right (μ : FieldLaw 2) {P Q : List RealTest}
    (hp : P.Perm Q) (N : List RealTest) : moment μ N P = moment μ N Q := by
  rw [moment_swap,moment_perm_left μ hp,← moment_swap]

theorem moment_comm_left (μ : FieldLaw 2) (f g : RealTest) (P N : List RealTest) :
    moment μ (f::g::P) N = moment μ (g::f::P) N :=
  moment_perm_left μ (List.Perm.swap _ _ _) N

theorem moment_comm_right (μ : FieldLaw 2) (f g : RealTest) (P N : List RealTest) :
    moment μ P (f::g::N) = moment μ P (g::f::N) :=
  moment_perm_right μ (List.Perm.swap _ _ _) P

theorem magnetic_add (ω : Field 2) (f g : RealTest) :
    magnetic ω (f + g) = magnetic ω f + magnetic ω g := by
  simp only [magnetic,componentTest,map_add,Complex.ofReal_add,mul_add]
  exact add_add_add_comm _ _ _ _

theorem moment_add_left (h : HasProducts μ) (f g : RealTest) (P N : List RealTest) :
    moment μ ((f+g)::P) N = moment μ (f::P) N + moment μ (g::P) N := by
  rw [moment,moment,moment,← integral_add (integrable_word h (f::P) N)
    (integrable_word h (g::P) N)]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [List.map_cons,List.prod_cons,magnetic_add,add_mul]

theorem moment_add_right (h : HasProducts μ) (f g : RealTest) (P N : List RealTest) :
    moment μ P ((f+g)::N) = moment μ P (f::N) + moment μ P (g::N) := by
  rw [moment_swap,moment_add_left h,map_add,← moment_swap,← moment_swap]

theorem moment_smul_left (μ : FieldLaw 2) (a : ℝ) (f : RealTest) (P N : List RealTest) :
    moment μ ((a • f)::P) N = (a : ℂ) * moment μ (f::P) N := by
  rw [moment,moment,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [List.map_cons,List.prod_cons,magnetic_smul_test,mul_assoc]

theorem moment_smul_right (μ : FieldLaw 2) (a : ℝ) (f : RealTest) (P N : List RealTest) :
    moment μ P ((a • f)::N) = (a : ℂ) * moment μ P (f::N) := by
  rw [moment_swap,moment_smul_left,map_mul,Complex.conj_ofReal,← moment_swap]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
