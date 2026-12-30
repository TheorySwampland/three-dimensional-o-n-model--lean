module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Future
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Exponent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Closure
import Mathlib.Tactic.Ring

/-! Inserting a trace at angle zero between two half-sphere
exponentials. Reflection identifies the result with a square-space
pairing against the exponential on the full sphere. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real
open Perturb (charge)
open Recovery.Strong.Magnetic (info)
open Recovery.Plane (future space project vacuum vacuum_ae reflected_complex mirror_preserving)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Acts (j : space Q →ₗᵢ[ℂ] H) (X : Field 2 → ℝ) (B : H →L[ℂ] H) : Prop :=
  ∀ Y Z : Lp ℂ 2 Q.toMeasure, ⇑Z =ᵐ[Q.toMeasure] (fun w => (X w : ℂ) * Y w) →
    B (j (project Q Y)) = j (project Q Z)

variable [CompleteSpace H] {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H} {c : ℝ}
    {X : Field 2 → ℝ} {B : H →L[ℂ] H} (h : TraceAction M j c X)

theorem Acts.on_vacuum (hb : Acts j X B) :
    B (j (vacuum Q)) = Dyson.realize j (Dyson.reading h) := by
  let y := (Complex.ofRealCLM.compLpL 2 Q.toMeasure) (Dyson.reading h)
  change _ = j (project Q y)
  rw [← show project Q (vacuum Q).val = vacuum Q from
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (vacuum Q)]
  refine hb _ _ ?_
  have he : ⇑y =ᵐ[Q.toMeasure] fun w => (X w : ℂ) :=
    (Complex.ofRealCLM.coeFn_compLp' _).trans ((Dyson.reading_ae h).fun_comp Complex.ofRealCLM)
  filter_upwards [he,vacuum_ae Q] with w hw hw'
  rw [hw,hw',mul_one]

include h in
private theorem product_mem {f : Field 2 → ℝ} (hf : MemLp f 2 Q.toMeasure) :
    MemLp (fun w => X w * f w) 2 Q.toMeasure := by
  refine (hf.const_mul c).of_le
    (h.measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable) (.of_forall fun w => ?_)
  rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg h.nonneg]
  exact mul_le_mul_of_nonneg_right (h.bound w) (norm_nonneg _)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include ha hn in
theorem Acts.on_exp (hb : Acts j X B) {y : Lp ℝ 2 Q.toMeasure} {σ : ℝ}
    (hσ : 0 < σ) (hy : Tame Q.toMeasure rate σ y)
    (hf : AEStronglyMeasurable[info future] (⇑y) Q.toMeasure) :
    charge B (j (expVector (hy.exp_mem rate_pos hσ))) =
      ⟪Dyson.reading h,exponential (mul_pos zero_lt_two hσ)
        (doubled_tame (mirror_preserving hν hS hl) hy)⟫_ℝ := by
  let hm := mirror_preserving hν hS hl
  have he := hy.exp_mem rate_pos hσ
  have hp := product_mem h he
  have hb' : B (j (project Q (lift he))) = j (project Q (lift hp)) := by
    refine hb _ _ ?_
    filter_upwards [lift_ae he,lift_ae hp] with w hw hw'
    rw [hw',hw,Complex.ofReal_mul]
  have hm' : ⇑(Lp.compMeasurePreservingₗᵢ ℂ zeroMirror hm (lift he)) =ᵐ[Q.toMeasure]
      fun w => (exp (y (zeroMirror w)) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ hm).trans (hm.quasiMeasurePreserving.ae_eq_comp (lift_ae he))
  have hY := continuous_exp.comp_aestronglyMeasurable hf
  rw [charge,expVector,hb',j.inner_map_map,← reflected_complex hν hS ha hl hn
    (lift_future he hY) (lift_future hp ((trace_future h).mul hY)),L2.inner_def,L2.inner_def]
  refine (integral_re (𝕜 := ℂ) (L2.integrable_inner _ _)).symm.trans (integral_congr_ae ?_)
  filter_upwards [hm',lift_ae hp,Dyson.reading_ae h,doubled_ae hm y,
    exponential_ae (mul_pos zero_lt_two hσ) (doubled_tame hm hy)] with w h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,h₅,h₄,exp_add]
  generalize exp (y w) = u
  generalize exp (y (zeroMirror w)) = v
  simp [mul_comm]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar
