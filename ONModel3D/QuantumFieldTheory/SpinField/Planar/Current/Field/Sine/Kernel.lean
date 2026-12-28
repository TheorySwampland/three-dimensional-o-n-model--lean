module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Harmonic
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Linear
import ONModel3D.StatisticalMechanics.Stiffness.Slab.Level

/-! The transverse two-charge row. The sign follows from coordinate
positivity on the product of circles. For domination one conditions on
the first coordinate before applying the free-component sign inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (tilt continuous_tilt)

open Stiffness.Slab (fieldKernel torusKernel)
open Average.Rotor (X Y continuous_X continuous_Y)
open scoped Topology

variable {h : ℝ} {L : Side}

/-- ⟨sin(2θ₀) sin(2θₓ)⟩ on the periodic cube. -/
def periodicSine (L : Side) (h : ℝ) (z : Cube L) : ℝ :=
  4 * LeeYang.mean (tilt betaChi (project L) 0 h)
    (fun σ => (X 0 σ * X z σ) * (Y 0 σ * Y z σ))

/-- The same two-charge row in the full-lattice state selected by the field. -/
def sine (h : ℝ) (x : Site) : ℝ :=
  4 * ∫ σ, (X 0 σ * X x σ) * (Y 0 σ * Y x σ) ∂(state h).toMeasure

open FixedCenter.Large.Projection FixedCenter.Large.Radial in
theorem periodic_sine_nonneg (hh : 0 ≤ h) (z : Cube L) : 0 ≤ periodicSine L h z := by
  let S : Poly (Cube L) 2 := act 0 Prod.fst (FixedCenter.Large.target (project L))
    (fun _ => betaChi) (fun _ => h) 0
  let p : Poly (Cube L) 2 :=
    (MvPolynomial.X (0,0) * MvPolynomial.X (z,0)) *
      (MvPolynomial.X (0,1) * MvPolynomial.X (z,1))
  have he : tilt (N := 2) betaChi (project L) 0 h = ev S := by
    rw [Kernel.tilt_eq_act, Stiffness.Slab.act_eq_energy]
    exact (FixedCenter.Large.Lift.energy_eq ..).symm
  have hp : (fun σ => (X 0 σ * X z σ) * (Y 0 σ * Y z σ)) = ev p := by
    funext σ
    simp only [p,ev_mul,ev_X]
    rfl
  rw [periodicSine,he,hp,mean_ev]
  refine mul_nonneg (by norm_num) (div_nonneg (total_nonneg ?_ ?_)
    (LeeYang.partition_pos (continuous_ev S)).le)
  · exact positive_act (fun _ => betaChi_pos.le) (fun _ => hh)
  · exact ((positive_X _).mul (positive_X _)).mul ((positive_X _).mul (positive_X _))

theorem periodic_sine_le (h : ℝ) (z : Cube L) :
    periodicSine L h z ≤ 4 * torusKernel (N := 2) 0 1 betaChi h (project L) z := by
  have hx : Continuous fun σ => X (0 : Cube L) σ * X z σ := (continuous_X (0 : Cube L)).mul (continuous_X z)
  have hy : Continuous fun σ => Y (0 : Cube L) σ * Y z σ := (continuous_Y (0 : Cube L)).mul (continuous_Y z)
  have ht := ExternalField.Decay.mean_pair_nonneg
    (u := Prod.fst) (v := FixedCenter.Large.target (project L)) (J := fun _ => betaChi)
    (w := Stiffness.Slab.profile (N := 2) 0 (fun _ => h)) (A := 0)
    (a := 1) (φ := fun σ => 1 - X 0 σ * X z σ) (fun _ => betaChi_pos.le)
    (Stiffness.Slab.profile_free (by decide)) (fun _ => rfl) 0 z
    (continuous_const.sub hx)
    (fun ε σ => by
      unfold X
      rw [FixedCenter.Large.Sign.flip_other _ _ _ (by decide),
        FixedCenter.Large.Sign.flip_other _ _ _ (by decide)])
    (fun σ => by
      refine sub_nonneg.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact (mul_le_mul (ExternalField.Decay.abs_coord_le 0 0 σ) (ExternalField.Decay.abs_coord_le z 0 σ)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  simp only [sub_mul,one_mul] at ht
  rw [← Stiffness.Slab.act_eq,← Kernel.tilt_eq_act] at ht
  change 0 ≤ LeeYang.mean (tilt betaChi (project L) 0 h) (fun σ =>
    Y 0 σ * Y z σ - (X 0 σ * X z σ) * (Y 0 σ * Y z σ)) at ht
  rw [
    LayerBridge.Capacity.mean_sub _ hy (hx.fun_mul hy) (continuous_tilt ..)] at ht
  rw [periodicSine]
  refine mul_le_mul_of_nonneg_left ((sub_nonneg.mp ht).trans_eq ?_) (by norm_num)
  rw [Kernel.tilt_eq_act]
  rfl

theorem sine_limit (hh : 0 < h) (x : Site) :
    Tendsto (fun L : Side => periodicSine L h (project L x)) atTop (𝓝 (sine h x)) :=
  (reading_limit hh x (fun a b => (a.val 0 * b.val 0) * (a.val 1 * b.val 1))
    (((continuous_X 0).mul (continuous_X x)).mul
      ((continuous_Y 0).mul (continuous_Y x)))).const_mul 4

theorem sine_bounds (hh : 0 < h) (x : Site) :
    0 ≤ sine h x ∧ sine h x ≤ 4 * fieldKernel (N := 2) betaChi 0 1 h x :=
  ⟨ge_of_tendsto' (sine_limit hh x) (fun _ => periodic_sine_nonneg hh.le _),
    le_of_tendsto_of_tendsto' (sine_limit hh x)
      ((Kernel.tendsto_torus (by decide) betaChi_pos hh x).const_mul 4)
      (fun _ => periodic_sine_le _ _)⟩

theorem sine_sum (hh : 0 < h) :
    Summable (sine h) ∧ Tendsto (fun L : Side => ∑ z, periodicSine L h z) atTop
      (𝓝 (∑' x, sine h x)) := by
  refine Kernel.sum_limit (N := 2) (i := 0) (j := 1) (by decide) (by decide) betaChi_pos hh
    (F := fun L => periodicSine L h) (C := 4) (d := 0) (sine_limit hh)
    (Eventually.of_forall fun L z => ?_)
  rw [abs_of_nonneg (periodic_sine_nonneg hh.le z),pow_zero,mul_one]
  exact (periodic_sine_le h z).trans (mul_le_mul_of_nonneg_left
    (Kernel.torus_le_sqrt (by decide) betaChi_pos.le h z) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
end
