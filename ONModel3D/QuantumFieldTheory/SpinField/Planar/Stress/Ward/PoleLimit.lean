module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Pair

/-! Leading tensor of the three-point function with one fixed magnetic
spectator. After multiplication by the cube of the scale its value is
the traceless angular projector with the measured Ward coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open QFTInfra.CFT Insertion.Radial Stress.Geometry
open StressTensor.Charge (e e_ne)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {u : Point 2}

def leading (Δ : ℝ) (A : Tensor) (u : Point 2) : ℝ :=
  -(3 * Δ) / (8 * Real.pi) * (1 / radius u ^ 3) * Fixed.contraction A (angular u)

theorem angular_neg (u : Point 2) : angular (-u) = angular u := by
  ext a b
  simp [angular, radius_neg]

private theorem angular_scaled (u : Point 2) {s : ℝ} (hs : 0 < s) :
    threePointPolarization (s • u) 0 e = angular (inversion u + s • inversion (e - s • u)) := by
  have he : (-s) • (inversion (0 - s • u) - inversion (e - s • u)) =
      inversion u + s • inversion (e - s • u) := by
    have hd := StressTensor.Charge.Shape.direction_identity hs u 0 0
    simp only [StressTensor.Charge.Shape.direction, smul_zero, add_zero, sub_zero] at hd
    exact hd
  rw [← he, neg_smul, angular_neg, angular_smul hs]
  rfl

theorem angular_limit (hu : u ≠ 0) :
    Tendsto (fun s => threePointPolarization (s • u) 0 e) (𝓝[>] (0:ℝ)) (𝓝 (angular u)) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he : Tendsto (fun s => e - s • u) (𝓝[>] (0:ℝ)) (𝓝 e) := by
    simpa only [zero_smul, sub_zero] using (hs.smul_const u).const_sub e
  have hi := (inv_continuousAt e_ne).tendsto.comp he
  have ha := (continuousAt_angular (inv_ne hu)).tendsto
  have ht : Tendsto (fun s => inversion u + s • inversion (e - s • u))
      (𝓝[>] (0:ℝ)) (𝓝 (inversion u)) := by
    simpa only [Function.comp_def, zero_smul, add_zero] using (hs.smul hi).const_add (inversion u)
  have hp := radius_pos hu
  have heq : angular (inversion u) = angular u :=
    angular_smul (by positivity : 0 < (radius u ^ 2)⁻¹) _
  rw [← heq]
  refine (ha.comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  exact (angular_scaled u hs').symm

theorem reference_limit (ht : HasStressThreePoint G Δ) (A : Tensor) (i : Fin 2)
    (hu : u ≠ 0) :
    Tendsto (headValue G A i ![i] ![e] u) (𝓝[>] 0) (𝓝 (leading Δ A u)) := by
  have h₀ := radius_pos hu
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he : Tendsto (fun s => s • u - e) (𝓝[>] (0:ℝ)) (𝓝 (-e)) := by
    simpa only [zero_smul, zero_sub] using (hs.smul_const u).sub_const e
  have hr := continuous_radius.continuousAt.tendsto.comp he
  rw [radius_neg, Pole.unit_radius] at hr
  have hd := (hr.pow 3).const_mul (radius u ^ 3)
  rw [one_pow, mul_one] at hd
  have ha := (continuous_contraction A).continuousAt.tendsto.comp (angular_limit hu)
  have h := ((((tendsto_const_nhds (x := (1:ℝ))).div hd (by positivity)).const_mul
    (-(3 * Δ) / (8 * Real.pi))).mul ha)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (hs.smul_const u).eventually_ne
    (show (0:ℝ) • u ≠ e by simpa using e_ne.symm)] with s hs' hne
  change 0 < s at hs'
  have hl : (Fin.cons (.inr A) (.inl ∘ Fin.cons i ![i]) : Fin 3 → Fin 2 ⊕ Tensor) =
      ![.inr A, .inl i, .inl i] := by funext j; fin_cases j <;> rfl
  have hy : (Fin.cons (s • u) (Fin.cons (0 : Point 2) ![e]) : Config 2 3) =
      ![s • u, 0, e] := by funext j; fin_cases j <;> rfl
  dsimp only [headValue, Pi.div_apply, Function.comp_apply]
  rw [hl, hy, ht i i _ _ _ (smul_ne_zero hs'.ne' hu) hne e_ne.symm, ite_eq_left rfl,
    zero_sub, radius_neg, Pole.unit_radius, Real.one_rpow, sub_zero, radius_smul hs'.le,
    mul_pow, Fixed.contraction]
  field_simp

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
