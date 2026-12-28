module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Similar

/-! Use the measured logarithmic rate as the candidate dimension. With
this single scalar specified, the separated kernel alone suffices for
scaling, even in the presence of a possible two-point contact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical Critical.Interaction NonGaussian MeasureTheory QFTInfra.Foundation
open FirstZero.Ball (RealWord)
open Speed (spacing)
open Equator.Magnetic (kernel)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p)

include hν hS hp hμ

theorem response_zero_of_homogeneous (i : Separate.Test)
    (h : ∀ r : Spacing, RealWord μ i.l (Dilation.probe r ∘ i.f) =
      (r.val ^ (-rate μ p - 3)) ^ i.n * Separate.read i μ) : response i p μ = 0 := by
  have h0 : Dilation.probe (spacing 0) ∘ i.f = i.f := by
    funext j
    apply SchwartzMap.ext
    intro x
    change i.f j (Real.exp (-(0 : ℝ)) • x) = _
    rw [neg_zero, Real.exp_zero, one_smul]
  have hd := hasDerivAt_pull_word hν hS hp hμ i.l i.f 0
  have he (u : ℝ) : RealWord μ i.l (Dilation.probe (spacing u) ∘ i.f) =
      Real.exp (u * ((rate μ p + 3) * i.n)) * Separate.read i μ := by
    rw [h, Real.rpow_def_of_pos (spacing u).property,
      show Real.log (spacing u).val = -u from Real.log_exp _, ← Real.exp_mul_natCast]
    congr 2
    ring
  dsimp only at hd
  rw [h0] at hd
  simp_rw [he] at hd
  have he' := hd.unique ((((hasDerivAt_id' (0 : ℝ)).mul_const _).exp).mul_const _)
  simp only [zero_mul, Real.exp_zero, one_mul, Separate.read] at he'
  rw [response, Separate.read]
  linear_combination he'

theorem scales_iff_kernel :
    (∃ Δ : ℝ, Scales μ Δ) ↔
      ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
        ∀ r : Spacing, kernel μ n l (r.val • x) = r.val ^ (n * rate μ p) * kernel μ n l x := by
  obtain ⟨_, _, hm, hk, _⟩ := Equator.Magnetic.reconstructs hν hS hp hμ
  constructor
  · rintro ⟨Δ, hd⟩ n l x hx r
    have hs := FirstZero.Ball.similar hm hk hd n l x hx 1 0 r.val (by simp) r.property
    rw [rate_eq_neg hν hS hp hμ hd]
    simpa only [Matrix.one_mulVec, add_zero, mul_neg, neg_mul] using! hs
  · intro hs
    apply (scales_iff_response_zero hν hS hp hμ).mpr
    intro i
    apply response_zero_of_homogeneous hν hS hp hμ i
    intro r
    refine Equator.Law.read_dilation hm.1 hk (Δ := -rate μ p) ?_ r i
    intro k l x hx s
    rw [neg_mul_neg]
    exact hs k l x hx s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
