module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Moving
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Probe
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-!
# Transfer from a one-arm estimate to a magnetic leg

The box mass is measured by a probe at the reciprocal integer radius.
The ratio of magnetic units compares this mesh to the original one.
No continuity of the specified normalization is needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction Scaling QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

open Scaling.Thermal.Dose (mesh mass_comparable probeMass)

/-- Uniform magnetic box bound at a moving positive physical radius. -/
theorem magnetic_box_rms (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {a : ℕ → Spacing} {p : ℕ → ℕ} {ρ : ℝ} (ha : Vanishing a) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      (z (a k)).val * Real.sqrt (boxSum ν (p k) / (p k : ℝ) ^ 3) ≤ C := by
  have ht := tendsto_radius_steps ha hρ hp
  let b (k : ℕ) := mesh (p k)
  have he : ∀ᶠ k in atTop, (b k).val = (p k : ℝ)⁻¹ :=
    (ht.eventually_gt_atTop 0).mono fun k hk => by
      simp only [b, mesh, reciprocal, max_eq_left (show 1 ≤ p k from hk)]
  have hb : Vanishing b :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)).congr'
      (he.mono fun _ hk => hk.symm)
  have hr : Tendsto (fun k => (a k).val / (b k).val) atTop (𝓝 ρ) :=
    hp.congr' (he.mono fun _ hk => by dsimp only; rw [hk, div_inv_eq_mul])
  have hg := tendsto_magnetic_between_meshes hν hS h hb hρ hr
  have hb' := Ratio.tendsto_atBot_of_vanishing hb
  have hl : HasFieldLimit atTop (fun k => law ν S z (b k)) μ :=
    ⟨h.convergence.1.comp hb', fun n f => ⟨(h.convergence.2 n f).1,
      fun k => (h.convergence.2 n f).2.1 (b k), (h.convergence.2 n f).2.2.comp hb'⟩⟩
  have hm := hg.mul (tendsto_probe_factor hS hl plateau)
  let D := ρ ^ (-Δ) * Real.sqrt (∫ ω, (ω (componentTest 0 plateau)) ^ 2 ∂μ.toMeasure)
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.sqrt_nonneg _)
  obtain ⟨L, _, hL, _, hc⟩ := mass_comparable hν hS plateau_ne_zero
  refine ⟨(D + 1) / Real.sqrt L, by positivity, ?_⟩
  filter_upwards [ht.eventually hc, ht.eventually_gt_atTop 0,
    hm.eventually_le_const (lt_add_one D)] with k hk hk' hu
  have hf : Real.sqrt L * Real.sqrt (boxSum ν (p k) / (p k : ℝ) ^ 3) ≤
      probeNorm ν S plateau (b k) := by
    have hbnd := hk.1
    rw [probeMass] at hbnd
    rw [← Real.sqrt_mul hL.le, ← mul_div_assoc]
    exact Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _,
      (div_le_iff₀ (by positivity : (0 : ℝ) < (p k : ℝ) ^ 3)).mpr hbnd⟩
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hL), mul_assoc, mul_comm _ (Real.sqrt L)]
  refine (mul_le_mul_of_nonneg_left hf (z (a k)).property.le).trans ?_
  simpa only [Pi.mul_apply, ← mul_assoc, div_mul_cancel₀ _ (z (b k)).property.ne'] using hu

theorem spinPrediction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ho : OneArmPrediction ν) : SpinPrediction z := by
  obtain ⟨A, hA, hbound⟩ := ho
  intro a p ρ ha hρ hp
  obtain ⟨C, hC, hc⟩ := magnetic_box_rms hν hS h ha hρ hp
  refine ⟨A * C, mul_pos hA hC, ?_⟩
  filter_upwards [(tendsto_radius_steps ha hρ hp).eventually hbound, hc] with k hk hu i
  change prediction ((z (a k)).val • (fun σ => (σ 0).val i : Observable)) (p k) ≤ _
  rw [prediction_smul, abs_of_pos (z (a k)).property]
  refine (mul_le_mul_of_nonneg_left (hk i) (z (a k)).property.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu hA.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
