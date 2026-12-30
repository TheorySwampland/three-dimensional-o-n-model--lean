module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Estimate
import Mathlib.Tactic.Linarith

/-! Relative entropy weighted by the squared norm of the vector. The
zero vector has weight zero. We keep both the support condition and
integrability under restriction to a smaller algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Mix

open Filter MeasureTheory Set
open Level.Relative
open Read.Mix (direction norm_direction direction_unit direction_smul direction_tendsto expect_smul)
open Corner.Linear (cost FiniteAt Supported Recovers relative_spectral direction_read recovers)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z u v Ω : H} {p q s t : ℝ}

def reading (M : VonNeumannAlgebra H) (x Ω : H) : ℝ :=
  ‖x‖ ^ 2 * cost M (direction x) Ω

structure Admissible (M : VonNeumannAlgebra H) (x Ω : H) : Prop where
  support : Supported M x Ω
  finite : x ≠ 0 → FiniteAt M (direction x) Ω

theorem Admissible.mono (h : Admissible M x Ω) (hΩ : ‖Ω‖ = 1) (hl : N ≤ M) :
    Admissible N x Ω :=
  ⟨h.support.mono hl,fun hx => integrable_mono hl (norm_direction hx) hΩ (h.finite hx)⟩

theorem admissible_zero (M : VonNeumannAlgebra H) (Ω : H) : Admissible M 0 Ω :=
  ⟨fun a _ _ => map_zero a,fun h => (h rfl).elim⟩

theorem reading_zero (M : VonNeumannAlgebra H) (Ω : H) : reading M 0 Ω = 0 := by simp [reading]

theorem reading_unit (hx : ‖x‖ = 1) (M : VonNeumannAlgebra H) (Ω : H) :
    reading M x Ω = cost M x Ω := by simp [reading,direction_unit hx,hx]

theorem reading_nonneg (M : VonNeumannAlgebra H) (x : H) (hΩ : ‖Ω‖ = 1) :
    0 ≤ reading M x Ω := by
  by_cases hx : x = 0
  · rw [hx,reading_zero]
  exact mul_nonneg (sq_nonneg _) (relative_nonneg M (norm_direction hx) hΩ)

theorem reading_mono (h : Admissible M x Ω) (hΩ : ‖Ω‖ = 1) (hl : N ≤ M) :
    reading N x Ω ≤ reading M x Ω := by
  by_cases hx : x = 0
  · rw [hx,reading_zero,reading_zero]
  exact mul_le_mul_of_nonneg_left (relative_mono hl (norm_direction hx) hΩ (h.finite hx))
    (sq_nonneg _)

theorem reading_tendsto {S : ℕ → VonNeumannAlgebra H} (h : Admissible M x Ω)
    (hΩ : ‖Ω‖ = 1) (hs : Recovers S M (direction x) Ω) :
    Tendsto (fun n => reading (S n) x Ω) atTop (𝓝 (reading M x Ω)) := by
  by_cases hx : x = 0
  · simp only [hx,reading_zero]
    exact tendsto_const_nhds
  exact (hs.cost_tendsto (norm_direction hx) hΩ (h.finite hx)).const_mul _

theorem reading_smul (M : VonNeumannAlgebra H) (x Ω : H) (hp : 0 < p) :
    reading M ((p:ℂ) • x) Ω = p^2 * reading M x Ω := by
  rw [reading,reading,direction_smul hp,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg hp.le,mul_pow,mul_assoc]

theorem Admissible.smul (h : Admissible M x Ω) (hp : 0 < p) :
    Admissible M ((p:ℂ) • x) Ω := by
  refine ⟨fun a ha he => ?_,fun hn => ?_⟩
  · rw [map_smul,h.support a ha he,smul_zero]
  · rw [direction_smul hp]
    exact h.finite (by intro hx; simp [hx] at hn)

theorem direction_support (h : Supported M x Ω) : Supported M (direction x) Ω := by
  intro a ha he
  rw [direction,map_smul,h a ha he,smul_zero]

theorem weight_direction {n : ℕ} (S : Spectrum M (Fin n)) (x : H) (i : Fin n) :
    ‖x‖^2 * S.weights (direction x) i = S.weights x i := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Spectrum.weights,Spectrum.weights,← Ray.expect_eq,← Ray.expect_eq]
  exact (direction_read x _).symm

theorem reading_shift {n m : ℕ} {R : Spectrum M (Fin n)} {S : Spectrum M (Fin m)}
    (hm : Factor M) (hr : R.Diagonal Ω) (hs : S.Diagonal z)
    (ha : Supported M x Ω) (hb : Supported M x z) :
    reading M x Ω - reading M x z =
      (∑ i, S.weights x i * Real.log (S.weights z i)) -
      ∑ i, R.weights x i * Real.log (R.weights Ω i) := by
  by_cases hx : x = 0
  · simp [hx,reading_zero,Spectrum.weights,Ray.weight]
  have he := relative_spectral (norm_direction hx) (direction_support ha) hr hm
  have hf := relative_spectral (norm_direction hx) (direction_support hb) hs hm
  rw [reading,reading,← mul_sub]
  have hu : cost M (direction x) Ω - cost M (direction x) z =
      (∑ i, S.weights (direction x) i * Real.log (S.weights z i)) -
      ∑ i, R.weights (direction x) i * Real.log (R.weights Ω i) := by
    linarith only [he,hf]
  rw [hu,mul_sub,Finset.mul_sum,Finset.mul_sum]
  simp only [← mul_assoc,weight_direction]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Mix
