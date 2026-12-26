module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear
import MaximalCorrelation.Covariance

/-! Two applications of Cauchy–Schwarz for magnetic four-point defects,
xy-cft/endpoint/square.md (3) and the final comparison. The first uses
an arbitrary signed combination with fixed opposite windows. The second
uses the graph inequality with a single fixed nonnegative window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {f g u v : RealTest}

theorem defect_comm_left (μ : FieldLaw 2) (f g u v : RealTest) :
    defect μ f g u v = defect μ g f u v := by
  rw [defect, defect, moment_comm_left μ f g [] [u,v]]
  ring

theorem defect_comm_right (μ : FieldLaw 2) (f g u v : RealTest) :
    defect μ f g u v = defect μ f g v u := by
  rw [defect, defect, moment_comm_right μ u v [f,g] [], add_comm]

theorem defect_swap (μ : FieldLaw 2) (f g u v : RealTest) :
    defect μ f g u v = defect μ u v f g := by
  rw [defect, defect, moment_re_comm μ [f] [u], moment_re_comm μ [f] [v],
    moment_re_comm μ [g] [u], moment_re_comm μ [g] [v], moment_re_comm μ [f,g] [u,v]]
  ring

theorem defect_add_left (hi : HasProducts μ) (a b g u v : RealTest) :
    defect μ (a + b) g u v = defect μ a g u v + defect μ b g u v := by
  simp only [defect, moment_add_left hi, Complex.add_re]
  ring

theorem defect_smul_left (μ : FieldLaw 2) (t : ℝ) (f g u v : RealTest) :
    defect μ (t • f) g u v = t * defect μ f g u v := by
  simp only [defect, moment_smul_left, Complex.re_ofReal_mul]
  ring

theorem defect_quadratic (hi : HasProducts μ) (f g u v : RealTest) (t : ℝ) :
    defect μ (t • f + g) (t • f + g) u v =
      defect μ f f u v * (t * t) + 2 * defect μ f g u v * t + defect μ g g u v := by
  rw [defect_add_left hi, defect_smul_left, defect_comm_left μ f (t • f + g),
    defect_comm_left μ g (t • f + g), defect_add_left hi, defect_add_left hi,
    defect_smul_left, defect_smul_left, defect_comm_left μ g f]
  ring

/-- The opposite pair is fixed but need not be a repeated test. -/
theorem Input.defect_sq_le (h : Input ν S z μ Δ) (hf : HasCompactSupport ⇑f)
    (hg : HasCompactSupport ⇑g) (hu : Window u) (hv : Window v) :
    defect μ f g u v ^ 2 ≤ defect μ f f u v * defect μ g g u v := by
  apply sq_le_of_quadratic
  intro t
  have ht : HasCompactSupport ⇑(t • f + g) :=
    (hf.smul_left (f := fun _ => t)).add hg
  rw [← defect_quadratic (hasProducts_limit h.limit)]
  exact h.defect_self_nonneg ht hu hv

/-- Four windows at arbitrary positions, with no separation or distinctness
assumption. Repeated arguments retain their multiplicity. -/
theorem Input.defect_pow_four_le (h : Input ν S z μ Δ) (hf : Window f) (hg : Window g)
    (hu : Window u) (hv : Window v) :
    defect μ f g u v ^ 4 ≤
      (defect μ f f u u * defect μ f f v v) * (defect μ g g u u * defect μ g g v v) := by
  have hfg := h.defect_sq_le hf.1 hg.1 hu hv
  have hff := h.defect_fixed_sq_le hf hu.1 hv.1
  have hgg := h.defect_fixed_sq_le hg hu.1 hv.1
  have hs := pow_le_pow_left₀ (sq_nonneg _) hfg 2
  rw [← pow_mul, mul_pow] at hs
  exact hs.trans (mul_le_mul hff hgg (sq_nonneg _) ((sq_nonneg _).trans hff))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
