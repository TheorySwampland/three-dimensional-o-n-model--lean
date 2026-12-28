module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Subtract

/-!
# A uniform reduction of the residual

The threshold depends on the demanded accuracy, but not on the pair, on the
multiple already subtracted or on the size of the bound. The coefficient of
the new multiple is controlled by the bound with one fixed constant.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Gap
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {G : Mixed} {Δ δ ε A : ℝ}

/-- One reduction for all sufficiently long pairs and all larger radii. -/
def Reduces (ν : ProbabilityMeasure (SpinConfiguration 2)) (ε T : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ u : ℝ, 0 < u → ∃ N : ℕ, ∀ ξ : Site, N ≤ reach ξ → ∀ s : ℕ,
    N * reach ξ ≤ s → ∀ (t : Point 2) (m : ℝ), 0 < m → Envelope ν ξ t ε m s →
      ∃ τ : Point 2, (∀ i, |τ i| ≤ T * m) ∧ ∀ k : ℕ, u * s ≤ k → k ≤ 2 * s →
        (k : ℝ) ^ 2 * prediction (residual ν ξ (t + τ)) k ≤ η * m

theorem reduces (hi : Input ν S z μ M W K Δ G) (hcl : Classified ν z G δ) (hε : 0 < ε)
    (hεδ : ε ≤ δ) (hA : 2 + ε < A) (hc : TailControl ν A) (h4 : Fourth ν A) :
    ∃ T : ℝ, 0 < T ∧ Reduces ν ε T := by
  obtain ⟨Q, hQ, hq⟩ := reading_bound hi.free hi.raw hi.limit hi.twist
  have hπ := Real.pi_pos
  refine ⟨16 * Real.pi * (Q * 128 ^ (2 + ε)), by positivity, ?_⟩
  intro η hη u hu
  by_contra hn
  push Not at hn
  choose ξ hξ s hs t m hm hE hbad using hn
  have hr : Tendsto (fun j => reach (ξ j)) atTop atTop := tendsto_atTop_mono hξ tendsto_id
  have hs' : ∀ K : ℕ, ∀ᶠ j in atTop, K * (reach (ξ j) + 1) ≤ s j := by
    intro K
    filter_upwards [eventually_ge_atTop (2 * K), eventually_ge_atTop 1] with j hj hj'
    have h₁ : 1 ≤ reach (ξ j) := hj'.trans (hξ j)
    calc
      _ ≤ K * (2 * reach (ξ j)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K * reach (ξ j) := by ring
      _ ≤ j * reach (ξ j) := Nat.mul_le_mul_right _ hj
      _ ≤ _ := hs j
  have hst : Tendsto s atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [hs' 1] with j hj
    have h₁ := hξ j
    dsimp only [id]
    omega
  let V := source ν ξ t m s hs'
  have hd : V.Degree (2 + ε) := source_degree hm hε hE
  obtain ⟨φ, hφ, H, hH⟩ := hd.exists_profile hst hi.free hi.raw hi.limit hi.twist
  have hn' := hst.comp hφ.tendsto_atTop
  have hr' := hr.comp hφ.tendsto_atTop
  have hsφ (K : ℕ) : ∀ᶠ j in atTop, K * (reach (ξ (φ j)) + 1) ≤ s (φ j) :=
    hφ.tendsto_atTop.eventually (hs' K)
  have hd' : (V.along hφ.tendsto_atTop).Degree (2 + ε) := hd.along hφ.tendsto_atTop
  have hv := center_vanishes hsφ hn'
  have hodd : ∀ (k : ℕ) (l : Fin k → Fin 2) (y : Config 2 k), Function.Injective (withCenter y) →
      H k l (withCenter (-y)) = -H k l (withCenter y) := by
    intro k l y hy
    refine odd_of_reflect hi.free hH (ζ := fun j => -ξ (φ j)) ?_ ?_
      (mesh_vanishing.comp hn') l hy
    · have h := hv.neg
      rw [neg_zero] at h
      refine h.congr fun j => ?_
      funext e
      simp [position]
    · intro j σ
      change (s (φ j) : ℝ) ^ 2 / m (φ j) * residual ν (ξ (φ j)) (t (φ j)) (σ ∘ Neg.neg) = _
      rw [residual_reflect, mul_neg]
      rfl
  obtain ⟨τ, hτ⟩ := hcl _ hn' _ (hd'.mono (by linarith : 2 + ε ≤ 2 + δ))
    (fun j => (residual_determinant ν _ _).smul _) H hH hodd
  have hbound (i : Fin 3) : |τ i| ≤ 16 * Real.pi * (Q * 128 ^ (2 + ε)) := by
    have he : ∀ᶠ j in atTop, prediction ((V.along hφ.tendsto_atTop).X j)
        ⌊(1 / 64 : ℝ) * (s ∘ φ) j⌋₊ ≤ 128 ^ (2 + ε) := by
      have h := hφ.tendsto_atTop.eventually (source_prediction (hs := hs') hm hε hE
        (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num))
      norm_num at h ⊢
      exact h
    have h := hq _ hn' _ H hH _ he i
    rw [hτ.component hi.threePoint i, abs_mul, abs_neg, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  obtain ⟨ψ, hψ, hnull⟩ := null_difference hi hA hε hc h4 hn' hr' hsφ hd' hH hτ
  have hsmall := null_uniform hi.twist (hn'.comp hψ.tendsto_atTop) hnull hu
    (by positivity : 0 < η / 8)
  obtain ⟨j, hj, hpos⟩ := (hsmall.and
    ((hn'.comp hψ.tendsto_atTop).eventually_gt_atTop 0)).exists
  let e := φ (ψ j)
  have hme := hm e
  have hse : 0 < (s e : ℝ) := Nat.cast_pos.mpr hpos
  obtain ⟨k, hk, hk', hlt⟩ := hbad e (m e • τ) fun i => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hme, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound i) hme.le
  have hp := hj k hk
  have hx : ((V.along hφ.tendsto_atTop).sub (bonds (fun j => ξ (φ j)) τ (s ∘ φ) hsφ)).X (ψ j) =
      ((s e : ℝ) ^ 2 / m e) • residual ν (ξ e) (t e + m e • τ) := by
    rw [residual_add, centered_smul, smul_sub, smul_smul, div_mul_cancel₀ _ hme.ne']
    rfl
  change prediction (((V.along hφ.tendsto_atTop).sub
    (bonds (fun j => ξ (φ j)) τ (s ∘ φ) hsφ)).X (ψ j)) k ≤ _ at hp
  rw [hx, prediction_smul, abs_of_pos (by positivity)] at hp
  have hk₀ : (k : ℝ) ≤ 2 * s e := by exact_mod_cast hk'
  have hfin : (k : ℝ) ^ 2 * prediction (residual ν (ξ e) (t e + m e • τ)) k ≤
      η / 2 * m e := by
    calc
      _ ≤ (2 * (s e : ℝ)) ^ 2 * prediction (residual ν (ξ e) (t e + m e • τ)) k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk₀ 2)
          (prediction_nonneg _ _)
      _ = 4 * m e * ((s e : ℝ) ^ 2 / m e *
          prediction (residual ν (ξ e) (t e + m e • τ)) k) := by field_simp; ring
      _ ≤ 4 * m e * (η / 8) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  nlinarith only [hlt, hfin, mul_pos hη hme]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
