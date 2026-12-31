module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.FieldSource
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! An exponential background gives a second probability law.
Reflection computes norms of additional insertions in this law,
with the same projection to the physical Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt

open scoped Topology
open Critical Critical.Interaction Filter MeasureTheory Real
open NonGaussian (betaChi)
open Planar.Recovery.Plane (future project mirror_preserving space)
open Planar.Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_twice)
open scoped ENNReal

theorem preserved {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → α} (h : MeasurePreserving g μ μ) {f : α → ℝ}
    (hf : Measurable f) (he : f ∘ g =ᵐ[μ] f) :
    MeasurePreserving g (μ.tilted f) (μ.tilted f) := by
  refine ⟨h.measurable,?_⟩
  classical
  ext s hs
  let F := fun a => ENNReal.ofReal (exp (f a) / ∫ x, exp (f x) ∂μ)
  have hm : Measurable F := by unfold F; fun_prop
  rw [Measure.map_apply h.measurable hs,tilted_apply,tilted_apply,
    ← lintegral_indicator (h.measurable hs),← lintegral_indicator hs,
    ← h.lintegral_comp (hm.indicator hs)]
  refine lintegral_congr_ae ?_
  filter_upwards [he] with w hw
  change f (g w) = f w at hw
  rw [Set.indicator_apply,Set.indicator_apply,Set.mem_preimage]
  unfold F
  rw [hw]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q P : FieldLaw 2} {J : space Q →ₗᵢ[ℂ] H} {u v y : Field 2 → ℝ}

/-- The three consequences of the magnetic realization used below. -/
structure Law (J : space Q →ₗᵢ[ℂ] H) (P : FieldLaw 2) (y : Field 2 → ℝ) : Prop where
  mirror : MeasurePreserving zeroMirror P.toMeasure P.toMeasure
  ac : P.toMeasure ≪ Q.toMeasure
  form : ∀ {f : Field 2 → ℝ} (he : MemLp (fun w => exp (y w)) 2 Q.toMeasure)
    (hf : MemLp (fun w => exp (y w) * f w) 2 Q.toMeasure),
    AEStronglyMeasurable[info future] f Q.toMeasure →
    ‖J (project Q (lift hf))‖^2 =
      ‖J (expVector he)‖^2 * ∫ w, f (zeroMirror w) * f w ∂P.toMeasure

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl hn in
theorem of_tilt (he : MemLp (fun w => exp (y w)) 2 Q.toMeasure)
    (hy : Measurable y) (hf : AEStronglyMeasurable[info future] y Q.toMeasure)
    (hz : J (expVector he) ≠ 0)
    (hp : P.toMeasure = Q.toMeasure.tilted (fun w => y (zeroMirror w) + y w)) : Law J P y := by
  have hm := mirror_preserving hν hS hl
  refine ⟨?_,?_,?_⟩
  · rw [hp]
    refine preserved hm ((hy.comp hm.measurable).add hy) (.of_forall fun w => ?_)
    simp only [Function.comp_apply,zeroMirror_twice,add_comm]
  · rw [hp]
    exact tilted_absolutelyContinuous _ _
  intro f h₀ h₁ h₂
  have hg := continuous_exp.comp_aestronglyMeasurable hf
  let Z := ‖J (expVector h₀)‖^2
  have hZ : Z ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have heq : (∫ w, exp (y (zeroMirror w) + y w) ∂Q.toMeasure) = Z := by
    unfold Z
    rw [J.norm_map,expVector,project_sq hν hS ha hl hn h₀ hg]
    exact integral_congr_ae (.of_forall fun w => exp_add _ _)
  rw [hp,integral_tilted,heq,J.norm_map,project_sq hν hS ha hl hn h₁ (hg.mul h₂),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  change exp (y (zeroMirror w)) * f (zeroMirror w) * (exp (y w) * f w) =
    Z * ((exp (y (zeroMirror w)+y w) / Z) • (f (zeroMirror w) * f w))
  rw [smul_eq_mul,exp_add]
  field_simp

variable {he : MemLp (fun w => exp (y w)) 2 Q.toMeasure}

def wave (J : space Q →ₗᵢ[ℂ] H) (he : MemLp (fun w => exp (y w)) 2 Q.toMeasure)
    (hu : MemLp (fun w => exp (y w) * exp (u w)) 2 Q.toMeasure) :=
  ‖J (expVector he)‖⁻¹ • J (project Q (lift hu))

theorem wave_sq (h : Law J P y) (hz : J (expVector he) ≠ 0)
    (hu : MemLp (fun w => exp (y w) * exp (u w)) 2 Q.toMeasure)
    (hf : AEStronglyMeasurable[info future] u Q.toMeasure) :
    ‖wave J he hu‖^2 = ∫ w, exp (u (zeroMirror w) + u w) ∂P.toMeasure := by
  have hn := norm_ne_zero_iff.mpr hz
  rw [wave,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),mul_pow,
    h.form he hu (continuous_exp.comp_aestronglyMeasurable hf),inv_pow,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hn),one_mul]
  exact integral_congr_ae (.of_forall fun w => (exp_add _ _).symm)

theorem wave_sub_sq (h : Law J P y) (hz : J (expVector he) ≠ 0)
    (hu : MemLp (fun w => exp (y w) * exp (u w)) 2 Q.toMeasure)
    (hv : MemLp (fun w => exp (y w) * exp (v w)) 2 Q.toMeasure)
    (hf : AEStronglyMeasurable[info future] u Q.toMeasure)
    (hg : AEStronglyMeasurable[info future] v Q.toMeasure) :
    ‖wave J he hu - wave J he hv‖^2 = ∫ w,
      (exp (u (zeroMirror w)) - exp (v (zeroMirror w))) * (exp (u w) - exp (v w)) ∂P.toMeasure := by
  let f := fun w => exp (u w) - exp (v w)
  have he' : (fun w => exp (y w) * exp (u w)) - (fun w => exp (y w) * exp (v w)) =
      (fun w => exp (y w) * f w) := by funext w; exact (mul_sub _ _ _).symm
  have h₁ : MemLp (fun w => exp (y w) * f w) 2 Q.toMeasure := he' ▸ hu.sub hv
  have hh : lift hu - lift hv = lift h₁ := by
    rw [lift_sub]
    exact Lp.ext ((lift_ae _).trans ((Filter.EventuallyEq.of_eq he').fun_comp Complex.ofReal
      |>.trans (lift_ae h₁).symm))
  have hn := norm_ne_zero_iff.mpr hz
  rw [wave,wave,← smul_sub,← map_sub,← map_sub,hh,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),mul_pow,
    h.form he h₁ ((continuous_exp.comp_aestronglyMeasurable hf).sub
      (continuous_exp.comp_aestronglyMeasurable hg)),inv_pow,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hn),one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt
end
