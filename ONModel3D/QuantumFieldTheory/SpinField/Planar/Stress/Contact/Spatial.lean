module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.RestoreStep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Variance

/-! Apply cubic parity to the restored observable. At physical radius at most
one its spatially averaged second moment gains at least two powers of
the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open NonGaussian

namespace ContactGrid

variable {n r r' t : ℕ} {b : Spacing} {x : Site}
    {Z : Finset Site} {q : Site → ℝ} {Y : Fin n → Finset Site} {g : Fin n → Site → ℝ}
    {l : Fin n → Fin 2} {R d M P U C L : ℝ} {X H : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}

def SpatialBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) : Prop :=
  ∀ (b : Spacing) (r : ℕ), 0 < r → b.val * r ≤ 1 → ∀ (X : Observable) (U : ℝ),
    IsBoundedObservable X → DependsOn X (box r : Set Site) → (∀ σ, |X σ| ≤ U) →
    StressParity X → ∀ (Z : Finset Site) (q : Site → ℝ) (P : ℝ), CenterBound b Z q P →
      (∫ σ, (spatialMean b Z q X σ)^2 ∂ν.toMeasure) ≤
        (C * U * P * (b.val * r)) ^ 2

theorem spatial_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ SpatialBound ν C := by
  obtain ⟨C, hC, hc⟩ := stress_variance hν
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro b r hr hr' X U hX hs hu ho Z q P hq
  have hp : 0 < b.val := b.property
  have hh := hc r hr X U hX hs hu ho Z (fun x => b.val ^ 3 * q x)
  have he : ∑ x ∈ Z, (b.val ^ 3 * q x)^2 =
      b.val ^ 3 * ∑ x ∈ Z, b.val ^ 3 * q x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he] at hh
  refine hh.trans ?_
  calc
    _ ≤ C * U^2 * (r : ℝ)^3 * (b.val^3 * P^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq.square (by positivity))
        (by positivity)
    _ = (Real.sqrt C * U * P * (b.val * r))^2 * (b.val * r) := by
      simp only [mul_pow, Real.sq_sqrt hC.le]
      ring
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hr'

theorem SpatialBound.pair (hc : SpatialBound ν C) (hC : 0 < C)
    (hsq : PacketSquare ν z n b R d L) (hL : 0 < L)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site))
    (hU : 0 ≤ U) (hu : ∀ σ, |X σ| ≤ U) (ho : StressParity X)
    (hr : 0 < r) (hr' : b.val * r ≤ 1)
    (hq : CenterBound b Z q P) (hg : PacketData b R M Z Y g) (l : Fin n → Fin 2) :
    |fullPairing ν X z b l Z q Y g| ≤ C * U * P * (b.val * r) * (Real.sqrt L * M ^ n) := by
  have hP := hq.pos
  have hp : 0 < b.val := b.property
  have hv := hc b r hr hr' X U hX hs hu ho Z q P hq
  have hb := (le_mul_of_one_le_right hp.le (show (1 : ℝ) ≤ r by exact_mod_cast hr)).trans hr'
  have hw := spatialMean_bounded hX b Z q
  have hi := (hw.mul hw).integrable ν
  simp only [← sq] at hi
  have ha := hsq.cauchy hL (by positivity) hi hv (hg.origin.full hb hg.pos.le hg.size) l
  rw [fullPairing_integral ν hX]
  rwa [windowCost_full] at ha

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
