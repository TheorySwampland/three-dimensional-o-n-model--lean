module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear

/-! Recover the scalar three-point coefficient from an observed shear
square. At the two exterior unit diagonals, the angular factor is the
sign of the face diagonal divided by two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Fixed Geometry
open scoped Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {P : Four} {Δ B : ℝ}

namespace Shear

theorem triple_amplitude (hc : G.IsConformal (fun _ => Δ)) (s : Bool) (i j : Fin 2) :
    G 3 ![.inr (polarization .shear), .inl i, .inl j] ![0, unitDiagonal s, -unitDiagonal s] =
      threePointAmplitude hc i j * 2 ^ (3 - 2 * Δ) * ((direction s : ℝ) / 2) := by
  have hp := unit_ne_zero s
  rw [threePoint_shape hc i j 0 _ _ hp.symm (neg_ne_zero.mpr hp).symm (unit_opposite s),
    threePointPolarization_antipodal hp, contraction_trace_adjustment, polarization_trace,
    radius_antipodal, zero_sub, zero_sub, neg_neg, radius_neg, unit_radius]
  simp only [mul_one, one_pow, div_one, inv_one, one_smul, mul_zero, sub_zero]
  exact congrArg (_ * ·) (shear_contraction s)

/-- Internal symmetry of the spin sector makes the amplitude a scalar matrix. -/
theorem amplitude_trace (hc : G.IsConformal (fun _ => Δ)) (hp : ScalarTrace P)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hs : HasPointSplitting G Δ B) (i j : Fin 2) :
    threePointAmplitude hc i j = if i = j then threePointAmplitude hc 0 0 else 0 := by
  have ht := triple_trace hp hm hs _ (polarization_symm .shear) i j true
  rw [triple_amplitude hc, triple_amplitude hc] at ht
  apply mul_right_cancel₀ (show (2 : ℝ) ^ (3 - 2 * Δ) ≠ 0 by positivity)
  apply mul_right_cancel₀ (show (direction true : ℝ) / 2 ≠ 0 by norm_num [direction])
  rw [ht]
  split <;> simp

/-- The common amplitude is determined by the measured radial square.
At this stage no sign of B is needed. -/
theorem amplitude_of_shear (hc : G.IsConformal (fun _ => Δ))
    (hK : ConformalFour P Δ) (hp : ScalarTrace P)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hs : HasPointSplitting G Δ B) (hB : B ≠ 0)
    (hl : Tendsto (shearSquare P Δ) (𝓝[>] 0) (𝓝 B)) :
    threePointAmplitude hc 0 0 = -(3 * Δ) / (8 * Real.pi) := by
  have hw := hl.const_mul (-(3 * Δ) / (8 * Real.pi * B))
  rw [show -(3 * Δ) / (8 * Real.pi * B) * B = -(3 * Δ) / (8 * Real.pi) by field_simp] at hw
  refine tendsto_nhds_unique (weighted_square_of_response hK hm (B := B) ?_) hw
  intro s i
  have hi : threePointAmplitude hc i i = threePointAmplitude hc 0 0 := by
    rw [amplitude_trace hc hp hm hs i i, ite_eq_left rfl]
  rw [← hi, ← triple_amplitude hc]
  have hu := unit_ne_zero s
  exact hs 2 ![.inl i, .inl i] ![unitDiagonal s, -unitDiagonal s] 0
    (injective_three hu.symm (neg_ne_zero.mpr hu).symm (unit_opposite s))
    _ (polarization_symm .shear)

end Shear

/-- The tensor and four-spin normalization determine the Ward coefficient
when the scalar pair trace is internally invariant. -/
theorem threePoint_of_shear_four (hc : G.IsConformal (fun _ => Δ))
    (hK : ConformalFour P Δ) (hp : Shear.ScalarTrace P)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hs : HasPointSplitting G Δ B) (hB : B ≠ 0)
    (hl : Tendsto (shearSquare P Δ) (𝓝[>] 0) (𝓝 B)) : HasStressThreePoint G Δ := by
  apply threePoint_of_amplitude hc
  intro i j
  rw [Shear.amplitude_trace hc hp hm hs i j, Shear.amplitude_of_shear hc hK hp hm hs hB hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
