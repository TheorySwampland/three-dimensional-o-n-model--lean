module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Interpolation

/-!
# Placed magnetic records without conformal invariance

The common frame uses Euclidean invariance of the cluster law and
the scale cancels in the ratio of physical radii. The same constant
works for all placements, probes and cluster laws.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball

open Critical NonGaussian Scaling MeasureTheory ProbabilityTheory QFTInfra.Foundation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {μ : FieldLaw 2} {p : RealTest} {C k : ℝ} {r s : ℕ}
    {Q : Matrix (Fin 3) (Fin 3) ℝ} {I J : Set Site} {b : Point 2}
    {X Y : Field 2 → ℝ} {U V : Set (Point 2)}

def Estimate (μ : FieldLaw 2) (U V : Set (Point 2)) (D : ℝ) : Prop :=
  ∀ (X Y : Field 2 → ℝ) (M : ℝ), Measurable[information U] X →
    Measurable[information V] Y → (∀ᵐ ω ∂μ.toMeasure, |X ω| ≤ M) → MemLp Y 2 μ.toMeasure →
      (∀ N : ℝ, (∀ᵐ ω ∂μ.toMeasure, |Y ω| ≤ N) →
        |covariance X Y μ.toMeasure| ≤ D * M * N) ∧
      covariance X Y μ.toMeasure ^ 2 ≤ D * M^2 * (∫ ω, Y ω ^ 2 ∂μ.toMeasure)

theorem Estimate.fourth (h : Estimate μ U V C)
    (hX : Measurable[information U] X) (hY : Measurable[information V] Y)
    (hx : MemLp X 4 μ.toMeasure) (hy : MemLp Y 2 μ.toMeasure) :
    covariance X Y μ.toMeasure ^ 4 ≤ C * (∫ ω, X ω ^ 4 ∂μ.toMeasure) *
      (∫ ω, Y ω ^ 2 ∂μ.toMeasure)^2 := by
  have hu := fourth_of_unit (information_le _) hX hx hy (fun f hf hb =>
    (h f Y 1 hf hY (.of_forall hb) hy).2)
  exact hu.trans_eq (by ring)

theorem placed (hc : Exterior.Bounded μ C)
    (hQ : Q.transpose * Q = 1) (hm : MeasurePreserving (motion Q hQ b) μ.toMeasure μ.toMeasure)
    (hk : 0 < k) (hs : 2*(1+r) ≤ s)
    (hi : I ⊆ (box r : Set Site)) (hj : J ⊆ (box s : Set Site)ᶜ) :
    Estimate μ (region Q b k I) (region Q b k J) (C * Real.sqrt ((1+(r:ℝ)) / s)) := by
  intro X Y M hX hY hM hy
  have hu := hX.mono (information_le _) le_rfl
  have hv := hY.mono (information_le _) le_rfl
  have hTm : AEMeasurable (motion Q hQ b) μ.toMeasure := hm.measurable.aemeasurable
  have he := covariance_map hu.aestronglyMeasurable hv.aestronglyMeasurable hTm
  have he' := integral_map hTm (hv.pow_const 2).aestronglyMeasurable
  rw [hm.map_eq] at he he'
  have hr : 0 < k * (1+(r:ℝ)) := by positivity
  have hs' : 2 * (k * (1+(r:ℝ))) ≤ k * s := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) hk.le
  have h₁ := local_inner hQ hk hi hX
  have h₂ := local_outer hQ hk hj hY
  have h₃ := hm.quasiMeasurePreserving.ae hM
  have hd : k * (1+(r:ℝ)) / (k*s) = (1+(r:ℝ)) / s :=
    mul_div_mul_left _ _ hk.ne'
  rw [he,he',← hd]
  exact ⟨fun N hN => (hc _ _ hr hs' _ _ M N h₁ h₂ h₃
    (hm.quasiMeasurePreserving.ae hN)).1,
    hc.second _ _ hr hs' _ _ M h₁ h₂ h₃ (hy.comp_measurePreserving hm)⟩

theorem actual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : RealTest) (μ : FieldLaw 2), p ≠ 0 → μ ∈ clusterLaws ν S p →
      ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose * Q = 1 →
      ∀ (b : Point 2) (k : ℝ), 0 < k → ∀ (r s : ℕ), 2*(1+r) ≤ s →
      ∀ I J : Set Site, I ⊆ (box r : Set Site) → J ⊆ (box s : Set Site)ᶜ →
        Estimate μ (region Q b k I) (region Q b k J) (C * Real.sqrt ((1+(r:ℝ)) / s)) := by
  obtain ⟨A,hA,ha⟩ := Exterior.clusters hν hS ht
  refine ⟨A,hA,?_⟩
  intro p μ hp h Q hQ b k hk r s hs I J hi hj
  exact placed (ha p μ h).1 hQ (preserves hν hS hp h hQ b) hk hs hi hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball
end
