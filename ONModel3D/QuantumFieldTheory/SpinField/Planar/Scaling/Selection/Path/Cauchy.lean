module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Operator
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Scalar Cauchy estimates for the control operator. The scalar tests
can be continued along individual complex lines, while the common
table space and the derivative in the comparison remain real. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Metric Set
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R M : ℝ}

/-- A common disk in every unit direction, tested by real functionals. -/
def SliceBound (f : X → Y) (x : X) (R M : ℝ) : Prop :=
  ∀ v : X, ‖v‖ = 1 → ∀ L : Y →L[ℝ] ℝ, ‖L‖ ≤ 1 →
    ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (ball 0 R) ∧
      (∀ z ∈ sphere 0 R, ‖g z‖ ≤ M) ∧
      (fun t : ℝ => (L (f (x + t • v)) : ℂ)) =ᶠ[𝓝 0] (fun t : ℝ => g t)

theorem SliceBound.derivative {f : X → Y} {x : X} (h : SliceBound f x R M)
    (hR : 0 < R) (hM : 0 ≤ M) (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ f x‖ ≤ M / R := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hM hR.le)
  intro v hv
  obtain ⟨L, hL, hl⟩ := exists_dual_vector'' ℝ (fderiv ℝ f x v)
  obtain ⟨g, hg, hb, he⟩ := h v hv L hL
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hreal := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
  have hcomplex : HasDerivAt g (deriv g 0) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact (hg.differentiableAt isOpen_ball (mem_ball_self hR)).hasDerivAt
  have hder := (hcomplex.comp_ofReal.congr_of_eventuallyEq he).unique hreal.ofReal_comp
  have hle := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hg hb
  rw [hder, Complex.norm_real, hl, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hle
  exact hle

/-- The only loss in the comparison is the original reciprocal gap
between the weights. The common radius is charged once. -/
theorem Operator.Bounds.of_slices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    {A : Operator E T} (hR : 0 < R) (hM : 0 ≤ M)
    (hw : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioo 0 r, ∀ z ∈ A.domain s,
      DifferentiableAt ℝ (A.response r s) z ∧ SliceBound (A.response r s) z R (M / (r - s)))
    (hd : ∀ z ∈ A.domain 1,
      DifferentiableAt ℝ A.feedback z ∧ SliceBound A.feedback z R M) :
    A.Bounds (M / R) := by
  constructor
  · intro r hr s hs z hz
    obtain ⟨hf, hb⟩ := hw r hr s hs z hz
    exact ⟨hf, (hb.derivative hR (div_nonneg hM (sub_nonneg.mpr hs.2.le)) hf).trans_eq
      (div_right_comm _ _ _)⟩
  intro z hz
  obtain ⟨hf, hb⟩ := hd z hz
  exact ⟨hf, hb.derivative hR hM hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
