module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Strip.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Ray.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two trace bounds apply uniformly to every positive
normal approximation. In the first moment the spherical factor
of degree Δ supplies the missing decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Strip

open Critical Filter MeasureTheory Set Real
open Critical.Rotation (Plane)
open Rigid.Special.Axis.Margin (slabTime slabTime_mass slabTime_nonneg slabTest slab)
open Rigid.Special.Axis.Reading (event event_preserving)
open scoped Topology ContDiff ENNReal

def massCost := ((4:ℝ)^(3/2/2 : ℝ)*4^(1/2/2 : ℝ)) * ∫ p, massModel p

def normCost (Δ : ℝ) := ((4:ℝ)^(3/4/2 : ℝ)*4^(1/4/2 : ℝ)) * √(flat (2*Δ) (normModel Δ)).toReal

theorem massCost_nonneg : 0 ≤ massCost :=
  mul_nonneg (by positivity) (integral_nonneg (fun p => rect_nonneg 0 (3/2) (massOrder-1) (1/2) p))

theorem normCost_nonneg (Δ : ℝ) : 0 ≤ normCost Δ := mul_nonneg (by positivity) (sqrt_nonneg _)

variable {A Δ s c : ℝ} {ψ : Plane → ℝ} {Q : FieldLaw 2}

theorem Fits.flat_bound (h : Fits (3-Δ) A s ψ) (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4))
    (hA : 0 ≤ A) (hs : 0 < s) :
    flat (2*Δ) ψ ≤ ENNReal.ofReal ((A*s^(normOrder Δ)*normCost Δ)^2) := by
  let K := (4:ℝ)^(3/4/2 : ℝ)*4^(1/4/2 : ℝ)
  let C := A*s^(normOrder Δ)*K
  have hC : 0 ≤ C := by unfold C K; positivity
  have hh (p) : ‖ψ p‖ₑ ≤ ‖C * normModel Δ p‖ₑ := by
    have hn : 0 ≤ normModel Δ p := rect_nonneg ..
    rw [Real.eNorm_of_nonneg (h.nonneg _),Real.eNorm_of_nonneg (mul_nonneg hC hn)]
    apply ENNReal.ofReal_le_ofReal
    exact h.interpolate (k := normOrder Δ) (a := 3/4) (b := 1/4) hA hs (by unfold normOrder; linarith only [hΔ.2])
      (by norm_num) (by norm_num) (by unfold normOrder; linarith only) p
  refine (flat_mono hh).trans_eq ?_
  rw [flat_smul,Real.eNorm_of_nonneg hC,← ENNReal.ofReal_pow hC,
    ← ENNReal.ofReal_toReal (norm_finite hΔ).ne,← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  change C^2 * _ = (A*s^(normOrder Δ)*(K * √(flat (2*Δ) (normModel Δ)).toReal))^2
  rw [← mul_assoc,mul_pow (A*s^(normOrder Δ)*K),Real.sq_sqrt ENNReal.toReal_nonneg]

theorem Fits.slab_norm (h : Fits (3-Δ) A s ψ) (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4))
    (hA : 0 ≤ A) (hs : 0 < s) (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hf : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (m : ℕ) :
    ‖Level.reading hu (slabTest m hf hc)‖ ≤ A*s^(normOrder Δ)*normCost Δ := by
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (normCost_nonneg _))
  rw [reading_sq]
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  exact (energy_le_flat (by linarith only [hΔ.1]) (SchwartzMap.continuous _).measurable
    (fun p => (RayReading.slab_lintegral hf hc m p).le)).trans (h.flat_bound hΔ hA hs)

theorem Fits.slab_mass (h : Fits (3-Δ) A s ψ) (hd : 0 ≤ Δ)
    (hA : 0 ≤ A) (hs : 0 < s) (hf : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (m : ℕ) :
    (∫ x, slabTest m hf hc x * Sphere.weight Δ x) ≤ A*s^massOrder*massCost := by
  let K := (4:ℝ)^(3/2/2 : ℝ)*4^(1/2/2 : ℝ)
  let C := A*s^massOrder*K
  let F := fun z : ℝ × Plane => slabTime m z.1 * (C * massModel z.2)
  have hi : Integrable (slabTime m) := (slabTime_continuous m).integrable_of_hasCompactSupport (slabTime_compact m)
  have hj : Integrable F := hi.mul_prod (mass_integrable.const_mul C)
  have hu : (∫ z, F z) = A*s^massOrder*massCost := by
    unfold F
    rw [Measure.volume_eq_prod,integral_prod_mul (slabTime m) (fun p => C * massModel p),
      slabTime_mass,one_mul,integral_const_mul]
    unfold C K massCost
    ring
  have hv : (∫ x, F (event x)) = A*s^massOrder*massCost :=
    (event_preserving.integral_comp event.toHomeomorph.toMeasurableEquiv.measurableEmbedding F).trans hu
  refine le_trans (integral_mono_of_nonneg ?_ (event_preserving.integrable_comp_of_integrable hj)
    (.of_forall fun x => ?_)) hv.le
  · exact .of_forall fun x => mul_nonneg
      (mul_nonneg (slabTime_nonneg _ _) (h.nonneg _)) (Sphere.weight_pos _ _).le
  let p := (event x).2
  change slabTime m (event x).1 * ψ p * Sphere.weight Δ x ≤ slabTime m (event x).1 * (C * massModel p)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (slabTime_nonneg _ _)
  have hw : Sphere.weight Δ x ≤ den p^(-Δ) := by
    simpa only [p,den,event.symm_apply_apply] using! weight_event_le hd (event x).1 (event x).2
  refine (mul_le_mul_of_nonneg_left hw (h.nonneg _)).trans ?_
  exact (h.weight Δ).interpolate (k := massOrder) (a := 3/2) (b := 1/2) hA hs (by norm_num [massOrder]) (by norm_num)
    (by norm_num) (by unfold massOrder; linarith only) p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Strip
end
