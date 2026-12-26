module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Price
import Mathlib.Tactic

/-! Translate the averaged tests while leaving the resistance field fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

namespace Weight

variable {T Ω : Type} [AddCommGroup T] [Fintype T] [TopologicalSpace Ω] [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Site →+ T} {h C J : ℝ}

structure Frame (μ : Measure Ω) (p : Site →+ T) (h C J : ℝ) where
  U : Ω → T → ℝ
  D : Ω → T → ℝ
  G : Ω → ℝ
  pos : 0 < C
  nonneg : 0 ≤ J
  field : 1 ≤ h * Fintype.card T
  test : ∀ i (g : Ω → ℝ), Continuous g → Integrable (fun σ => g σ * U σ i) μ
  positive : ∀ σ i, 0 < D σ i
  square : ∀ i, Integrable (fun σ => D σ i ^ 2) μ
  moment : ∀ i, (∫ σ, D σ i ^ 2 ∂μ) ≤ C
  finite : Integrable G μ
  total : (∫ σ, G σ ∂μ) ≤ C * J
  mass : ∀ᵐ σ ∂μ, ∑ i, (√h * U σ i) ^ 2 / D σ i ≤ G σ
  edge : ∀ j, ∀ᵐ σ ∂μ, ∑ i, (U σ i - U σ (i + FixedCenter.Large.Spectrum.step p j)) ^ 2 /
    D σ i ≤ G σ

namespace Frame

variable (F : Frame μ p h C J)

def pair (b : Ω → T → ℝ) (x : T) :=
  ∫ σ, ∑ i, b σ (i+x) * F.U σ i ∂μ

theorem pair_integrable {b : Ω → T → ℝ} (hb : Continuous b) (x : T) :
    Integrable (fun σ => ∑ i, b σ (i+x) * F.U σ i) μ :=
  integrable_finsetSum _ fun i _ => F.test i _ ((continuous_apply _).comp hb)

theorem pair_sub {b : Ω → T → ℝ} (hb : Continuous b) (x y : T) :
    F.pair b (x+y) - F.pair b x =
      ∫ σ, ∑ i, b σ (i+(x+y)) * (F.U σ i - F.U σ (i+y)) ∂μ := by
  rw [pair, pair, ← integral_sub (F.pair_integrable hb _) (F.pair_integrable hb _)]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight y) (fun i => b σ (i+x) * F.U σ i)]
  simp only [Equiv.coe_addRight, add_right_comm _ y x, add_assoc]

variable [OpensMeasurableSpace Ω] [CompactSpace Ω] [IsFiniteMeasure μ]

theorem tested {a : ℝ} {b X : Ω → T → ℝ} (ha : 0 < a) (hb : Continuous b)
    (hm : ∀ i, (∫ σ, b σ i ^ 4 ∂μ) ≤ C / a^2)
    (hX : ∀ᵐ σ ∂μ, ∑ i, X σ i ^ 2 / F.D σ i ≤ F.G σ) :
    |∫ σ, ∑ i, b σ i * X σ i ∂μ| ≤ rate T C J / √a :=
  bound F.pos.le ha F.nonneg F.positive F.square F.moment
    (fun i => (((continuous_apply i).comp hb).pow 4).integrable_of_hasCompactSupport
      (.of_compactSpace _)) hm F.finite F.total hX

theorem pair_step {a : ℝ} {b : Ω → T → ℝ} (ha : 0 < a) (hb : Continuous b)
    (hm : ∀ i, (∫ σ, b σ i ^ 4 ∂μ) ≤ C / a^2) (x : T) (j : Fin 3) :
    |F.pair b (x + FixedCenter.Large.Spectrum.step p j) - F.pair b x| ≤ rate T C J / √a := by
  rw [F.pair_sub hb]
  exact F.tested (b := fun σ i => b σ (i+(x+FixedCenter.Large.Spectrum.step p j))) ha
    (continuous_pi fun _ => (continuous_apply _).comp hb) (fun i => hm _) (F.edge j)

end Frame
end Weight


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
