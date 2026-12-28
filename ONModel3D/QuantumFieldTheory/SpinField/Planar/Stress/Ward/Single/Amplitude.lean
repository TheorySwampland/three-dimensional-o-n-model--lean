module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Converse

/-! Recover the single-stress three-point function from the measured
shear. Only the magnetic response to the six pairs enters the argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Fixed Stress.Geometry Shear
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}

theorem polarized_reading (hp : G.IsPrimary (fun _ => Δ)) (hg : IsPolarized G)
    (s : Bool) (i j : Fin 2) :
    G 3 ![.inr (polarization .shear), .inl i, .inl j] ![0, unitDiagonal s, -unitDiagonal s] =
      polarizedAmplitude Δ hg i j * 2 ^ (3 - 2 * Δ) * ((direction s : ℝ) / 2) := by
  have hu := unit_ne_zero s
  rw [polarized_shape hp hg i j 0 _ _ hu.symm (neg_ne_zero.mpr hu).symm (unit_opposite s),
    threePointPolarization_antipodal hu, contraction_trace_adjustment, polarization_trace,
    radius_antipodal, zero_sub, zero_sub, neg_neg, radius_neg, unit_radius]
  simp only [mul_one, one_pow, div_one, inv_one, one_smul, mul_zero, sub_zero]
  exact congrArg (_ * ·) (shear_contraction s)

theorem polarized_threePoint (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (hp : G.IsPrimary (fun _ => Δ)) (hg : IsPolarized G)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K₀ 4 l x)
    (hs : HasPointSplitting G Δ B) (hB : B ≠ 0)
    (hl : Tendsto (shearSquare (K₀ 4) Δ) (𝓝[>] 0) (𝓝 B)) : HasStressThreePoint G Δ := by
  have hK : ConformalFour (K₀ 4) Δ := by
    intro l x hx
    refine ⟨?_, (h.primary 4 l x hx).2⟩
    simpa only [Nat.cast_ofNat] using (h.primary 4 l x hx).1
  have ht : ScalarTrace (K₀ 4) := fun i j _ hx =>
    kernel_pair_trace h.internal h.reconstruction.1 h.separated i j hx
  have ha (i j : Fin 2) :
      polarizedAmplitude Δ hg i j = if i = j then polarizedAmplitude Δ hg 0 0 else 0 := by
    have he := triple_trace ht hm hs _ (polarization_symm .shear) i j true
    rw [polarized_reading hp hg, polarized_reading hp hg] at he
    apply mul_right_cancel₀ (show (2:ℝ) ^ (3-2*Δ) ≠ 0 by positivity)
    apply mul_right_cancel₀ (show (direction true : ℝ) / 2 ≠ 0 by norm_num [direction])
    rw [he]
    split <;> simp
  have hw := hl.const_mul (-(3*Δ) / (8*Real.pi*B))
  rw [show -(3*Δ) / (8*Real.pi*B) * B = -(3*Δ) / (8*Real.pi) by field_simp] at hw
  have h₀ : polarizedAmplitude Δ hg 0 0 = -(3*Δ) / (8*Real.pi) := by
    refine tendsto_nhds_unique (weighted_square_of_response hK hm (B := B) ?_) hw
    intro s i
    have hu := unit_ne_zero s
    have hi : polarizedAmplitude Δ hg i i = polarizedAmplitude Δ hg 0 0 := by
      rw [ha i i, ite_eq_left rfl]
    rw [← hi, ← polarized_reading hp hg]
    exact hs 2 ![.inl i, .inl i] ![unitDiagonal s, -unitDiagonal s] 0
      (injective_three hu.symm (neg_ne_zero.mpr hu).symm (unit_opposite s))
      _ (polarization_symm .shear)
  exact threePoint_of_polarizedAmplitude hp hg fun i j => by rw [ha i j, h₀]

theorem ordered_threePoint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K₀ 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    HasStressThreePoint (Shear.Single.ordered K₀ Δ B) Δ :=
  polarized_threePoint h (Shear.Single.primary hν hS h B) (Shear.Single.polarized hν hS h B)
    (fun l x _ => congrFun (Shear.Single.ordered_spin _ _ _ _ l) x)
    (Shear.Single.splitting hν hS h B) hB hl

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
