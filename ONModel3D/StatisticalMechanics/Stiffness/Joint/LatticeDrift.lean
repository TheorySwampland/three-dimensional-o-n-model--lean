module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeVariation
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.TransverseMean

/-! The variation of a joint field converges in mean square to a constant, the
contact coefficient times the overlap with the gradient plus the mean rotated spin
times the overlap with the angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative testMul testMul_apply)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- Midpoint sampling of convergent tests does not change the limit. -/
theorem tendsto_bondTest (i : Fin 3) {f : Scale → RealTest} {φ : RealTest}
    (h : Tendsto (fun r => sampleNorm (f r - φ)) atTop (𝓝 0)) :
    Tendsto (fun r => sampleNorm (bondTest r i (f r) - φ)) atTop (𝓝 0) := by
  have h0 : shiftProbe 0 φ = φ := by
    ext z
    simp
  have hh : Tendsto (fun r : Scale => -half r i) atTop (𝓝 0) := by
    have h1 := ((tendsto_inv_scale.const_mul (2:ℝ)⁻¹).smul_const (Pi.single i 1 : Point 2)).neg
    simp only [mul_zero, zero_smul, neg_zero] at h1
    exact h1.congr fun r => by rw [half, mul_inv]
  have h2 := (tendsto_shiftProbe φ 0).comp hh
  rw [h0] at h2
  have h3 := (h.const_mul 17).add h2
  rw [mul_zero, zero_add] at h3
  refine squeeze_zero' (.of_forall fun r => apply_nonneg _ _) ?_ h3
  filter_upwards [eventually_ge_atTop (⟨1, zero_lt_one⟩ : Scale)] with r hr
  have h4 : bondTest r i (f r) - φ = bondTest r i (f r - φ) + (bondTest r i φ - φ) := by
    ext z
    simp only [bondTest, sub_apply, add_apply, shiftProbe_apply]
    ring
  rw [h4]
  exact (map_add_le_add _ _ _).trans (add_le_add (sampleNorm_bondTest_le hr i _) le_rfl)

/-- The limit of the densities of a variation. -/
def limitDensity (g : RealTest) (w : Test) : Test
  | none => testMul g (w none)
  | some i => testMul (w (some i)) (axisDerivative i g)

theorem tendsto_density (g : RealTest) (w : Test) (a : Option (Fin 3)) :
    Tendsto (fun r => sampleNorm (density r g w a - limitDensity g w a)) atTop (𝓝 0) := by
  cases a with
  | none =>
    have h (r : Scale) : sampleNorm (density r g w none - limitDensity g w none) = 0 := by
      rw [show density r g w none = limitDensity g w none from rfl, sub_self, map_zero]
    simp only [h]
    exact tendsto_const_nhds
  | some i =>
    refine tendsto_bondTest i ?_
    have hc : Continuous fun f : RealTest => testMul (w (some i)) f :=
      (SchwartzMap.smulLeftCLM ℝ (⇑(w (some i)))).continuous
    have h1 := (continuous_sampleNorm.tendsto 0).comp (tendsto_sub_nhds_zero_iff.mpr
      ((hc.tendsto _).comp (tendsto_slope g i)))
    rw [map_zero] at h1
    exact h1

/-- The two sites of one bond at the origin. -/
theorem dependsOn_response (y : SpinSpace N) (a : Option (Fin 3)) :
    ∃ B : Set Site, B.Finite ∧ DependsOn (response β T y a) B := by
  cases a with
  | none =>
    refine ⟨{0}, Set.finite_singleton _, fun σ τ h => ?_⟩
    change ⟪y, T (σ 0).val⟫_ℝ = ⟪y, T (τ 0).val⟫_ℝ
    rw [h 0 rfl]
  | some i =>
    refine ⟨{0, Pi.single i 1}, (Set.finite_singleton _).insert _, fun σ τ h => ?_⟩
    change β * ⟪T (σ 0).val, T (σ (Pi.single i 1)).val⟫_ℝ = β * ⟪T (τ 0).val, T (τ (Pi.single i 1)).val⟫_ℝ
    rw [h 0 (.inl rfl), h _ (.inr rfl)]

theorem variation_eq (hβ : 0 < β) (hν : IsPhase β ν) (y : SpinSpace N) (g : RealTest) (w : Test) :
    variation (Ward.contact β ν T T 0) ⟪y, T (magnetization ν)⟫_ℝ g w =
      ∑ a, (∫ z, limitDensity g w a z) * ∫ σ, response β T y a σ ∂ν.toMeasure := by
  have h1 (i : Fin 3) : (∫ σ, response β T y (some i) σ ∂ν.toMeasure) =
      Ward.contact β ν T T 0 := by
    rw [contact_eq hβ hν T 0 i]
    exact integral_const_mul _ _
  have h2 : (∫ σ, response β T y none σ ∂ν.toMeasure) = ⟪y, T (magnetization ν)⟫_ℝ := by
    have hi : Integrable (fun σ : SpinConfiguration N => (σ 0).val) ν.toMeasure :=
      (Ward.continuous_site 0).integrable_of_hasCompactSupport (.of_compactSpace _)
    change (∫ σ, ((innerSL ℝ y).comp T) (σ 0).val ∂ν.toMeasure) = _
    rw [ContinuousLinearMap.integral_comp_comm _ hi]
    rfl
  rw [Fintype.sum_option]
  simp only [h1, h2]
  rw [variation, dot, ← Finset.sum_mul, add_comm, mul_comm (Ward.contact β ν T T 0),
    mul_comm ⟪y, T (magnetization ν)⟫_ℝ]
  refine congrArg₂ (· + ·) (congrArg (· * _) ?_) (congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_))
  · exact integral_congr_ae (.of_forall fun z => (testMul_apply g (w none) z).symm)
  · refine integral_congr_ae (.of_forall fun z => ?_)
    exact (mul_comm _ _).trans (testMul_apply (w (some i)) (axisDerivative i g) z).symm

/-- The variation of a joint field converges to a constant in mean square. -/
theorem tendsto_drift (hβ : 0 < β) (hν : IsPhase β ν) (y : SpinSpace N) (g : RealTest) {w : Test}
    (hw : Compact w) :
    Tendsto (fun r => ∫ σ, (drift β T y r g w σ -
      variation (Ward.contact β ν T T 0) ⟪y, T (magnetization ν)⟫_ℝ g w) ^ 2 ∂ν.toMeasure)
        atTop (𝓝 0) := by
  have hr : IsReflectionPositiveState ν.toMeasure :=
    reflectionPositive_of_maximal hβ hν.stationary hν.gibbs hν.length
  rw [variation_eq hβ hν]
  let L (a : Option (Fin 3)) : ℝ :=
    (∫ z, limitDensity g w a z) * ∫ σ, response β T y a σ ∂ν.toMeasure
  have h1 (a : Option (Fin 3)) : Tendsto (fun r => ∫ σ, (average r (density r g w a)
      (response β T y a) σ - L a) ^ 2 ∂ν.toMeasure) atTop (𝓝 0) := by
    obtain ⟨B,hB,hd⟩ := dependsOn_response (β := β) (T := T) y a
    exact tendsto_average hr (response β T y a) hB hd (fun r => compact_density r g hw a)
      (tendsto_density g w a)
  have h2 := (tendsto_finsetSum Finset.univ fun a _ => h1 a).const_mul 4
  rw [Finset.sum_const_zero, mul_zero] at h2
  refine squeeze_zero (fun r => integral_nonneg fun _ => sq_nonneg _) (fun r => ?_) h2
  have hc (a : Option (Fin 3)) : Continuous fun σ =>
      (average r (density r g w a) (response β T y a) σ - L a) ^ 2 :=
    ((continuous_average (compact_density r g hw a) r _).sub continuous_const).pow 2
  rw [← integral_finsetSum _ fun a _ => Twist.integrable (hc a), ← integral_const_mul]
  refine integral_mono (Twist.integrable (((continuous_drift y r g hw).sub continuous_const).pow 2))
    (Twist.integrable (continuous_const.mul (continuous_finsetSum _ fun a _ => hc a))) fun σ => ?_
  change (drift β T y r g w σ - ∑ a, L a) ^ 2 ≤ 4 * ∑ a, _
  rw [drift, ← Finset.sum_sub_distrib]
  exact sq_sum_le_card_mul_sum_sq.trans_eq (by simp)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
