module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Tail.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarAmplitude
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Conditional amplitude comparison after revealing clusters

The full graph is retained in the orthogonal coordinate. The transverse
coordinate has a signed terminal table and an additional decreasing
weight. Raising all terminal amplitudes and aligning their signs gives
a reference law to which the FKG inequality applies.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail

open Critical Critical.AxialComparison MeasureTheory
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (x y : E → V) (J K : E → ℝ) (M : Finset V)

def profile (b : V → I) (τ : V → Bool) (u : V → I) : ℝ :=
  signPartition x y J (otherBlock (put M b u)) * pinZ x y K M (put M b u) τ

theorem profile_pos (b : V → I) (τ : V → Bool) (u : V → I) :
    0 < profile x y J K M b τ u :=
  mul_pos (signPartition_pos _ _ _ _) (pinZ_pos _ _ _ _ _ _)

theorem continuous_profile (b : V → I) (τ : V → Bool) : Continuous (profile x y J K M b τ) :=
  ((continuous_sign_numerator x y J 0).comp (continuous_otherBlock.comp (continuous_put M b))).mul
    ((continuous_pinZ x y K M τ).comp (continuous_put M b))

theorem profile_eq (b : V → I) (τ : V → Bool) :
    profile x y J K M b τ = jointWeight (term x y M) (bondPower x y)
      (fun u => signedBond x y K M τ (put M b u)) (strengths M x y J (otherBlock b)) := by
  funext u
  simp only [profile, pinZ_eq, jointWeight, Uncolored.partition, strengths, put_other, signPartition]
  rw [mul_comm]

theorem aligned_profile :
    profile x y K K M 1 (fun _ => false) = jointWeight (term x y M) (bondPower x y)
      (strengths M x y K 1) (strengths M x y K (otherBlock 1)) := by
  funext u
  simp only [profile, pinZ_aligned, jointWeight, Uncolored.partition, strengths, put_other, signPartition]
  rw [mul_comm]

variable {J K}

theorem profile_block (hk : 0 ≤ K) :
    BlockPartition (profile x y K K M 1 (fun _ => false)) := by
  rw [aligned_profile]
  exact ((strengths_ferromagnetic M x y hk 1).block _).combine
    ((strengths_ferromagnetic M x y hk (otherBlock 1)).block _)

theorem profile_relative (hk : 0 ≤ K) (hj : K ≤ J) (b : V → I) (τ : V → Bool) :
    Relative (profile x y J K M b τ) (profile x y K K M 1 (fun _ => false)) := by
  rw [aligned_profile, profile_eq]
  exact relative_jointWeight _ _ (strengths_ferromagnetic M x y hk _).toIncreasing
    (signed_dominated M x y hk b τ)
    (strengths_increased M x y hk hj (antitone_otherBlock (fun i => (b i).property.2)))

/-- A decreasing likelihood can include the penalties of all closed
edges from revealed clusters to the remaining sites. -/
theorem compare_profile (hk : 0 ≤ K) (hj : K ≤ J)
    (b : V → I) (τ : V → Bool) {w : (V → I) → ℝ}
    (hw : Continuous w) (hp : ∀ u, 0 < w u) (hm : Antitone w)
    {F : (V → I) → ℝ} (hF : Continuous F) (hmono : Monotone F)
    {c : ℝ} (h : let P := profile x y K K M 1 (fun _ => false)
      (∫ u, F (put M 1 u) * P u ∂Measure.pi fun _ => amplitudePrior) ≤
        c * ∫ u, P u ∂Measure.pi fun _ => amplitudePrior) :
    let Q := fun u => profile x y J K M b τ u * w u
    (∫ u, F (put M b u) * Q u ∂Measure.pi fun _ => amplitudePrior) ≤
      c * ∫ u, Q u ∂Measure.pi fun _ => amplitudePrior := by
  intro Q
  let P := profile x y K K M 1 (fun _ => false)
  have hP : BlockPartition P := profile_block x y M hk
  have hQ : Continuous Q := (continuous_profile x y J K M b τ).mul hw
  have hpos (u) : 0 < Q u := mul_pos (profile_pos _ _ _ _ _ _ _ u) (hp u)
  have hr : Relative Q P := by
    intro u v e
    dsimp only [Q, P]
    rw [mul_right_comm, mul_right_comm _ (w u)]
    exact mul_le_mul (profile_relative x y M hk hj b τ u v e) (hm e) (hp v).le
      (mul_nonneg (profile_pos _ _ _ _ _ _ _ _).le (hP.pos v).le)
  have h1 : Continuous (fun u => F (put M 1 u)) := hF.comp (continuous_put M 1)
  have hb : Continuous (fun u => F (put M b u)) := hF.comp (continuous_put M b)
  have hcmp := Amplitude.mean_le amplitudePrior hP hQ hpos hr h1
    (fun _ _ e => hmono (put_mono M le_rfl e))
  have hq := Amplitude.positive_integral amplitudePrior hQ hpos
  have hpp := Amplitude.positive_integral amplitudePrior hP.continuous hP.pos
  refine le_trans ?_ ((div_le_iff₀ hq).mp (hcmp.trans ((div_le_iff₀ hpp).mpr h)))
  exact integral_mono ((hb.fun_mul hQ).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((h1.fun_mul hQ).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun u => mul_le_mul_of_nonneg_right (hmono (put_one M b u)) (hpos u).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail
end
