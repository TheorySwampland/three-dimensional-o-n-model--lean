module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.EquatorStep
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.EquatorAxis
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.EquatorLift

/-! The normalized zonal identity for each circular harmonic,
embedding/charge-axis.md (1). The equatorial recurrence determines all
coefficients from the value at the pole, including a zero pole value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Length

variable {N : ℕ+} {i j a b : Fin N}

theorem equatorMoment_circle (hij : i ≠ j) (hab : a ≠ b) (hN : 1 < N.val)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (l : ℕ) :
    let F := circleForm a b U
    let G := circleForm i j (LinearIsometryEquiv.refl ℝ (SpinSpace N))
    equatorMoment i j F l = (F (pole i))^l * equatorMoment i j G l := by
  intro F G
  have hg : G (pole i) = 1 := circleForm_pole hij
  induction l using Nat.twoStepInduction with
  | zero => simp only [equatorMoment_zero,pow_zero,one_mul]
  | one => rw [equatorMoment_one hij,equatorMoment_one hij,mul_zero]
  | more n ih _ =>
    have hne : (N.val:ℂ) + n - 1 ≠ 0 := by
      have hn : 1 < (N.val:ℝ) := by exact_mod_cast hN
      intro he
      have hx := congrArg Complex.re he
      simp only [Complex.sub_re,Complex.add_re,Complex.natCast_re,Complex.one_re,
        Complex.zero_re] at hx
      linarith only [hx,hn,Nat.cast_nonneg (α := ℝ) n]
    have he : ((N.val:ℂ) + n - 1) * equatorMoment i j F (n+2) =
        -((n:ℂ)+1) * (F (pole i))^2 * equatorMoment i j F n :=
      equatorMoment_step hij hab U n
    have he' : ((N.val:ℂ) + n - 1) * equatorMoment i j G (n+2) =
        -((n:ℂ)+1) * (G (pole i))^2 * equatorMoment i j G n :=
      equatorMoment_step hij hij _ n
    apply mul_left_cancel₀ hne
    rw [he,mul_left_comm _ (_^(n+2)),he',hg,ih,pow_add]
    ring

theorem integral_circleForm (hij : i ≠ j) (hab : a ≠ b) (hN : 1 < N.val)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (l : ℕ) (s : Spin N) :
    (∫ g : ↥(fixGroup i), (circleForm a b U (spinAction g.val s.val))^l
      ∂(uniformFix i).toMeasure) =
    (circleForm a b U (pole i))^l * ↑((zonal i j l).eval (s.val i)) := by
  rw [← integral_circleForm_pole hij l s]
  exact integral_power_of_equator hij (by rw [circleForm_pole hij,mul_one])
    (equatorMoment_circle hij hab hN U) l s

theorem fixedAverage_harmonic (hij : i ≠ j) (hab : a ≠ b) (hN : 1 < N.val)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (l : ℕ) (s : Spin N) :
    fixedAverage i (fun x => harmonic a b l (U x)) s.val =
      (zonal i j l).eval (s.val i) * harmonic a b l (U (pole i)) := by
  let f (g : ↥(fixGroup i)) := (circleForm a b U (spinAction g.val s.val))^l
  have hc : Continuous f := ((continuous_circleForm a b U).comp
    ((continuous_fixAction i).comp (continuous_id'.prodMk continuous_const))).pow _
  have hi : Integrable f (uniformFix i).toMeasure :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_re hi).trans ?_
  change (∫ g : ↥(fixGroup i), (circleForm a b U (spinAction g.val s.val))^l
    ∂(uniformFix i).toMeasure).re = _
  rw [integral_circleForm hij hab hN U,harmonic_apply_isometry,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]

end Length

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
