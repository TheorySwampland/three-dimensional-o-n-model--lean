module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Band

/-!
# Determinant estimate on arbitrary point words

The fixed row factors enter only the test-dependent prefactor, so
the same exponential rate serves for every energy band.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ C : ℝ}

/-- The part of the endpoint estimate with its rate constant specified. -/
def AtRate (K : Kernel 2) (Δ C : ℝ) : Prop :=
  ∀ (k : ℕ) (x y : Fin k → Word), ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
    |(Matrix.of fun i j => Endpoint.pairing K Δ n (x i) (y j)).det| ≤
      D * (C^k / Real.sqrt (k.factorial : ℝ))^n

theorem point_upper (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (he : AtRate (spin G) Δ C) :
    Upper (vector G Δ) (1 / 256) (1 / 256)
      (fun k => C^k / Real.sqrt (k.factorial : ℝ)) := by
  intro k f
  obtain ⟨D,hD,hd⟩ := he k f f
  let w (i : Fin k) := ((f i).scale Δ)⁻¹ * energy Δ (f i).length 256
  have hw : 0 < ∏ i, w i := Finset.prod_pos fun i _ =>
    mul_pos (inv_pos.mpr ((f i).scale_pos Δ)) (energy_pos _ _ (by norm_num))
  refine ⟨(∏ i, w i) * D,mul_pos hw hD,fun n => ?_⟩
  let M := Matrix.of fun i j => Endpoint.pairing (spin G) Δ n (f i) (f j)
  have hM : (Matrix.of fun i j =>
      ⟪vector G Δ (f i), flow G Δ ((1 / 256) * (1 / 256)^n) (vector G Δ (f j))⟫_ℝ) =
      Matrix.of fun i j => w i * M i j := by
    ext i j
    exact point_formula hc ho n (f i) (f j)
  rw [hM,Matrix.det_mul_column,abs_mul,abs_of_pos hw,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd n) hw.le

/-- The exact counting bound with the given endpoint constant. -/
theorem dimension_of_rate (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (hC : 0 < C) (he : AtRate (spin G) Δ C) (p : ℝ) :
    FiniteDimensional ℝ (Band G Δ p) ∧
      (Module.finrank ℝ (Band G Δ p) : ℝ) ≤ Real.exp 1 * C^2 * (256 : ℝ)^(2*p) := by
  have h := dimension hc ho step_valid step_valid hC (dense_point G Δ)
    (point_upper hc ho he) p
  rw [div_eq_mul_inv,one_div,Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 256),
    inv_pow,inv_inv,sq ((256 : ℝ)^p),← Real.rpow_add (by norm_num : (0 : ℝ) < 256),
    ← two_mul] at h
  exact h


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
