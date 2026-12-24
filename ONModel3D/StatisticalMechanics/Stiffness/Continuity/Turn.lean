module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Corner
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Cross
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Limit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The diagonal twist symbol changes at a bounded rate when the momentum
turns away from the plane transverse to the bond along a face diagonal. The
rate depends on the state only through two values of the current kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

theorem norm_exp_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have he : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub,mul_one,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F F₁ : Momentum → ℂ}

/-- The density of the covariance kernel of one current. -/
def currentDensity (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T : SpinSpace N →L[ℝ] SpinSpace N) (i : Fin 3) (F : Momentum → ℂ) (t : Torus) : ℝ :=
  ((Ward.contact β ν T T i : ℂ) - F (toZone t)).re

theorem current_density (hr : IsReflectionPositiveState ν.toMeasure) (hT : T.adjoint = -T)
    {i : Fin 3} (hF : HasSymbol (twist β ν T T i i) 0 F) :
    Density (Ward.pairing β ν T T i i) (currentDensity β ν T i F) :=
  density_of_symbol (pairing_symbol hF) fun x => by
    rw [← current_autocov hr hT,autocov_neg hr (current_local i ν).memLp]

theorem current_nonneg (hr : IsReflectionPositiveState ν.toMeasure) (hT : T.adjoint = -T)
    {i j l : Fin 3} (hji : j ≠ i) (hjl : j ≠ l) (hil : i ≠ l)
    (hF : HasSymbol (twist β ν T T i i) 0 F) {k : Momentum} (hk : k ∈ interior zone)
    (h0 : k ≠ 0) : 0 ≤ ((Ward.contact β ν T T i : ℂ) - F k).re := by
  have h := (twist_axis hr hT hF hji hjl hil hk h0 hk h0 rfl rfl le_rfl).1
  rw [Complex.sub_re,Complex.ofReal_re]
  linarith

/-- The frame of the diagonal of the first two axes. -/
abbrev faceFrame : Frame := Frame.diagonal 0 1 2 (by decide) (by decide) (by decide)

abbrev faceHalf : faceFrame.HalfPeriod :=
  Frame.diagonalHalf 0 1 2 (by decide) (by decide) (by decide)

theorem current_tame (hr : IsReflectionPositiveState ν.toMeasure) (hT : T.adjoint = -T)
    (hF : HasSymbol (twist β ν T T 0 0) 0 F) (hF₁ : HasSymbol (twist β ν T T 1 1) 0 F₁)
    (M : ℕ) (u : Torus) (x : Site)
    (hx : x = faceFrame.normal.v ∨ x = faceHalf.mark ∨ x = faceFrame.normal.v - faceHalf.mark) :
    Tame (mass faceFrame (fun t => currentDensity β ν T 0 F t + currentDensity β ν T 1 F₁ t) M u)
      (fun j => ∫ t, wave faceFrame.normal.v t ^ j *
        (wave x t * ((faceFrame.bump M (t - u) * currentDensity β ν T 0 F t : ℝ) : ℂ)) ∂haar) := by
  have hv : faceFrame.normal.v = (Pi.single 0 1 - Pi.single 1 1 : Site) := by
    change (Pi.single 0 1 + Pi.single 1 (-1) : Site) = _
    rw [Pi.single_neg,sub_eq_add_neg]
  have hm : faceHalf.mark = (Pi.single 0 1 : Site) := rfl
  obtain ⟨y,hy,rfl⟩ : ∃ y : Site, 0 ≤ y 0 - y 1 ∧ y - Pi.single 1 1 = x := by
    rcases hx with rfl | rfl | rfl
    · exact ⟨Pi.single 0 1,by simp,hv.symm⟩
    · exact ⟨Pi.single 0 1 + Pi.single 1 1,by simp,by rw [add_sub_cancel_right,hm]⟩
    · exact ⟨0,by simp,by rw [hv,hm]; abel⟩
  have hc := coupled_current (β := β) (i := 0) (j := 1) (l := 2) (by decide) (by decide)
    (by decide) hr hT hy
  refine cross_tame hr hc (current_density hr hT hF) (current_density hr hT hF)
    (current_density hr hT hF₁) (fun z z' _ _ => ?_) (fun z z' _ _ => ?_) M u
  · rw [current_covariance hr hT,add_sub_add_right_eq_sub]
  · rw [current_covariance hr hT,add_sub_add_right_eq_sub]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
