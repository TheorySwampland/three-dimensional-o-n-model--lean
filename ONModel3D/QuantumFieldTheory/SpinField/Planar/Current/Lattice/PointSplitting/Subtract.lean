module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Step

/-!
# The multiple of the current at one radius

A failure at every threshold would give a sequence of residuals with a
common degree bound. Its limit is a multiple of the current by the
classification. After subtraction nothing is visible to separated spins,
so the closure of local sources contradicts the failure.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open Stress.Fixed.Construction.Displacement.Report (SingleBox)
open Stress.Fixed.Gap
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {G : Mixed} {Δ δ ε a : ℝ}
    {ξ : ℕ → Site} {s : ℕ → ℕ}

/-- The inputs on the lattice state and on its current. -/
structure Input (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ) (G : Mixed) : Prop where
  free : IsFreeBoundaryState betaChi ν
  raw : IsRawField S
  limit : IsConformalScalingLimit ν S z μ M W K Δ
  twist : BoundedTwist
  bond : BoundedPrediction
  box : SingleBox ν
  separated : HasLatticeCorrelations ν (Current.observable z) G
  conformal : ScalarCurrentKernel.IsConformal G (fun _ => Δ)
  threePoint : HasCurrentThreePoint G Δ

theorem centered_smul (ξ : Site) (c : ℝ) (t : Point 2) :
    centered ξ (c • t) = c • centered ξ t := by
  simp only [centered, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]

/-- The subtracted bonds in the units of the scale. -/
def bonds (ξ : ℕ → Site) (τ : Point 2) (s : ℕ → ℕ)
    (hs : ∀ K : ℕ, ∀ᶠ j in atTop, K * (reach (ξ j) + 1) ≤ s j) : PointSource s where
  X j := ((s j : ℝ) ^ 2) • centered (ξ j) τ
  r j := reach (ξ j) + 1
  bounded j := (centered_bounded (ξ j) τ).smul _
  support j := fun _ _ h => congrArg (_ * ·) (centered_local (ξ j) τ h)
  shrinks := hs

theorem bonds_degree (hi : Input ν S z μ M W K Δ G)
    (hξ : Tendsto (fun j => reach (ξ j)) atTop atTop)
    (hs : ∀ K : ℕ, ∀ᶠ j in atTop, K * (reach (ξ j) + 1) ≤ s j) (τ : Point 2) :
    (bonds ξ τ s hs).Degree 2 := by
  obtain ⟨B, hB, N, hN⟩ := middle_prediction hi.twist hi.bond
  refine ⟨4 * ((∑ i, |τ i|) * B + 1), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
  filter_upwards [floor_window hs hu.1 hu.2.le, hξ.eventually_ge_atTop N] with j ⟨h₁, h₂, h₃, h₄⟩ hj
  change prediction (((s j : ℝ) ^ 2) • centered (ξ j) τ) _ ≤ _
  generalize ⌊u * (s j : ℝ)⌋₊ = k at h₁ h₂ h₃ h₄ ⊢
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr h₃
  have hu' := hu.1
  have hc := centered_prediction (fun i => hN (ξ j) hj i k (by omega)) τ
  rw [prediction_smul, abs_of_nonneg (by positivity)]
  calc
    _ = ((s j : ℝ) / k) ^ 2 * ((k : ℝ) ^ 2 * prediction (centered (ξ j) τ) k) := by field_simp
    _ ≤ (2 / u) ^ 2 * ((∑ i, |τ i|) * B + 1) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h₄ 2) (hc.trans (by linarith))
        (mul_nonneg (by positivity) (prediction_nonneg _ _)) (by positivity)
    _ = _ := by
      rw [Real.rpow_neg hu'.le, Real.rpow_two]
      field_simp
      ring

theorem center_vanishes (hs : ∀ K : ℕ, ∀ᶠ j in atTop, K * (reach (ξ j) + 1) ≤ s j)
    (hn : Tendsto s atTop atTop) :
    Tendsto (fun j => position (mesh (s j)) (ξ j)) atTop (𝓝 0) := by
  have h := (bonds ξ 0 s hs).support_vanishes hn
  refine squeeze_zero_norm (fun j => ?_) h
  have hp := (mesh (s j)).property.le
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hp (Nat.cast_nonneg _))).mpr fun i => ?_
  rw [Real.norm_eq_abs, position, abs_mul, abs_of_nonneg hp]
  refine mul_le_mul_of_nonneg_left ((coordinate_le _ i).trans ((radius_le_reach _).trans ?_)) hp
  change (reach (ξ j) : ℝ) ≤ ((reach (ξ j) + 1 : ℕ) : ℝ)
  exact_mod_cast Nat.le_succ _

/-- A source and the bonds with the same limit differ by a null source. -/
theorem null_difference (hi : Input ν S z μ M W K Δ G) {A : ℝ} (hA : 2 + ε < A) (hε : 0 < ε)
    (hc : TailControl ν A) (h4 : Fourth ν A) (hn : Tendsto s atTop atTop)
    (hξ : Tendsto (fun j => reach (ξ j)) atTop atTop)
    (hs : ∀ K : ℕ, ∀ᶠ j in atTop, K * (reach (ξ j) + 1) ≤ s j) {V : PointSource s}
    (hd : V.Degree (2 + ε)) {H : PointSource.Family} (hH : V.Profile ν z H) {τ : Point 2}
    (hτ : Multiple G H τ) :
    ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ,
      ((V.sub (bonds ξ τ s hs)).along hφ.tendsto_atTop).Null := by
  have hu := (bonds_degree hi hξ hs τ).mono (by linarith : (2 : ℝ) ≤ 2 + ε)
  have hw := hd.sub hu
  obtain ⟨φ, hφ, H', hH'⟩ := hw.exists_profile hn hi.free hi.raw hi.limit hi.twist
  refine ⟨φ, hφ, vanishes hi.free hi.raw hi.limit hi.twist hi.box hc h4 (by linarith) hA
    (hn.comp hφ.tendsto_atTop) (hw.along hφ.tendsto_atTop)
    (invisible_of_profile hi.free hi.raw hi.limit (hn.comp hφ.tendsto_atTop) hH' ?_)⟩
  intro m l y hy
  have hm : Vanishing (mesh ∘ s ∘ φ) := mesh_vanishing.comp (hn.comp hφ.tendsto_atTop)
  let x (j : ℕ) : Fin m → Site := Stencil.site (mesh (s (φ j))) ∘ y
  have hx : Tendsto (fun j => position (mesh (s (φ j))) ∘ x j) atTop (𝓝 y) :=
    Stencil.tendsto_config hm (tendsto_const_nhds (x := y))
  have hx' : Tendsto (fun j => position (mesh (s (φ j))) ∘
      (Fin.cons 0 (x j) : Fin (m + 1) → Site)) atTop (𝓝 (withCenter y)) := by
    simp only [position_cons, position_zero]
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · simpa using tendsto_pi_nhds.mp hx k
  have h₁ := hH'.converges tendsto_id l [] _ _ hy hx'
  have h₂ := hH.converges hφ.tendsto_atTop l [] _ _ hy hx'
  have h₃ := centered_limit hi.separated
    (fun u => (hi.conformal.correlations.smooth (m + 1) u).continuousOn) hm l hy hx
    ((center_vanishes hs hn).comp hφ.tendsto_atTop) τ
  rw [one_mul] at h₁ h₂
  have h₄ := h₂.sub h₃
  rw [show derivatives [] (H m l) (withCenter y) = _ from hτ m l y hy, sub_self] at h₄
  refine tendsto_nhds_unique h₁ (h₄.congr' ?_)
  filter_upwards [(hn.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with j hj
  have hw' := spinWord_bounded z (mesh (s (φ j))) l (x j)
  change V.mixedWord ν z l (φ j) (Fin.cons 0 (x j)) - (mesh (s (φ j))).val⁻¹ ^ 2 *
      pairing ν (centered (ξ (φ j)) τ) (spinWord z (mesh (s (φ j))) l (x j)) =
    ((V.sub (bonds ξ τ s hs)).along hφ.tendsto_atTop).mixedWord ν z l j (Fin.cons 0 (x j))
  rw [PointSource.mixedWord_zero, PointSource.mixedWord_zero, mesh_val (show 0 < s (φ j) from hj), inv_inv,
    ← pairing_smul]
  unfold pairing
  rw [← integral_sub (((V.bounded _).mul hw').integrable ν)
    ((((centered_bounded _ _).smul _).mul hw').integrable ν)]
  exact integral_congr_ae (.of_forall fun σ => (sub_mul _ _ _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
