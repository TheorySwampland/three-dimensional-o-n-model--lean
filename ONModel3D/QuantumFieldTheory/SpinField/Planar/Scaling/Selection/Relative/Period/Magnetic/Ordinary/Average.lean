module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Leg

/-! Independent normalized local tests read the normalized kernel
within its oscillation on the support of the product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary

open Critical QFTInfra.Foundation Stress Finset
open Filter MeasureTheory Metric
open Equator.Rigid (normalizedKernel normalizedLaw)
open Letter.Packet.Field Letter.Packet.Field.Plane
open Stress.Multiple.Expansion.Window (placeTest)
open Speed.Depth.Radial.Magnetic.Spin (leg leg_ae)
open Selection.Return.Local.Response (fieldIntegral UniformMoment)
open Vertex (unit)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ δ ε : ℝ} (w : Radial.System Q Δ) {q : ℕ}

local notation "K" => normalizedKernel Q
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

theorem average (k : Fin q → Fin 2) {x : Config 2 q} (hx : Function.Injective x)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Fin q → RealTest, (∀ i, Localized (x i) δ (f i)) →
      dist (fieldIntegral (fun i => leg w (k i) (f i))) (K q k x) ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (w.geometry.continuous q k x hx) ε hε
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro f hf
  let W (y : Config 2 q) := ∏ i, f i (y i)
  have hw : (∫ y, W y) = 1 := by
    rw [show (∫ y, W y) = ∏ i, ∫ z, f i z from
      integral_fin_nat_prod_volume_eq_prod (E := fun _ => Point 2) (fun i => ⇑(f i))]
    exact prod_eq_one fun i _ => (hf i).mass
  have hi : Integrable W := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hw)
  obtain ⟨hm,h⟩ := w.moments q k f (fun i => (hf i).compact)
  have h₁ : fieldIntegral (fun i => leg w (k i) (f i)) =
      ∫ y, K q k y * W y := by
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [ae_all_iff.mpr fun i => leg_ae w (k i) (f i)] with ω hω
    exact prod_congr rfl fun i _ => hω i
  have h₂ : (∫ y, K q k x * W y) = K q k x := by rw [integral_const_mul,hw,mul_one]
  rw [h₁,dist_eq_norm]
  rw [← h₂]
  rw [← integral_sub hm (hi.const_mul _)]
  refine (norm_integral_le_of_norm_le (hi.const_mul ε) (.of_forall fun y => ?_)).trans_eq ?_
  · rw [← sub_mul,norm_mul]
    change ‖K q k y - K q k x‖ * ‖W y‖ ≤ ε * W y
    by_cases hy : W y = 0
    · rw [hy,norm_zero,mul_zero,mul_zero]
    have hdist : dist y x ≤ δ/2 := by
      rw [dist_pi_le_iff (half_pos hδ).le]
      intro i
      have hne : f i (y i) ≠ 0 := (prod_ne_zero_iff.mp hy) i (mem_univ _)
      exact ((hf i).near _ (subset_tsupport _ hne)).le
    rw [← dist_eq_norm,Real.norm_of_nonneg (show 0 ≤ W y from
      prod_nonneg fun i _ => (hf i).positive _)]
    exact mul_le_mul_of_nonneg_right (hd (hdist.trans_lt (half_lt_self hδ))).le
      (prod_nonneg fun i _ => (hf i).positive _)
  rw [integral_const_mul,hw,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary
end
