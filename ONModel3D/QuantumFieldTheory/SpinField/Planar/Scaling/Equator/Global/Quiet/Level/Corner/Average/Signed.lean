module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Average.Quotient
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Layer
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first variation with a signed test. A smooth majorant supported
in the same open interval reduces this to two nonnegative tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average

open Filter MeasureTheory Set
open scoped Topology

variable {a b c d s t h B C K L ε α β : ℝ} {η F G U V P : ℝ → ℝ}

variable {ρ : ℝ → C(Circle, ℝ) → ℝ} {f g u v : C(Circle, ℝ)}

theorem split_test (hη : ContDiff ℝ 1 η) (hs : tsupport η ⊆ Ioo a b) :
    ∃ F G : ℝ → ℝ, η = F - G ∧ ContDiff ℝ 1 F ∧ tsupport F ⊆ Ioo a b ∧ 0 ≤ F ∧
      ContDiff ℝ 1 G ∧ tsupport G ⊆ Ioo a b ∧ 0 ≤ G := by
  have hc : IsCompact (tsupport η) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) (hs.trans Ioo_subset_Icc_self)
  obtain ⟨U,ho,hu,hv,_⟩ := exists_open_between_and_isCompact_closure hc isOpen_Ioo hs
  obtain ⟨f,hf,hn,h₁,h₂⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    ho (isClosed_tsupport η) hu
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hη.continuous.continuousOn
  let G (r : ℝ) := |C| * f r
  have hg : ContDiff ℝ 1 G := contDiff_const.mul hf
  have hg' : tsupport G ⊆ Ioo a b := by
    refine tsupport_mul_subset_right.trans ?_
    rwa [tsupport,h₁]
  have hp : 0 ≤ G := fun r => mul_nonneg (abs_nonneg _) (hn (mem_range_self r)).1
  refine ⟨η+G,G,(add_sub_cancel_right ..).symm,hη.add hg,
    (tsupport_add _ _).trans (union_subset hs hg'),?_,hg,hg',hp⟩
  intro r
  by_cases hr : r ∈ tsupport η
  · have h : |η r| ≤ C := hC r hr
    change 0 ≤ η r + |C| * f r
    rw [(h₂ r).mp hr,mul_one]
    linarith only [(abs_le.mp h).1,le_abs_self C]
  rw [Pi.add_apply,image_eq_zero_of_notMem_tsupport hr,zero_add]
  exact hp r

private theorem variation_sub (l : OrderedLayer ρ B) (w₁ : Window F a b K) (w₂ : Window G a b L)
    (h : ℝ) (f : C(Circle, ℝ)) :
    variation ρ (F-G) h f = variation ρ F h f - variation ρ G h f := by
  have hi {η : ℝ → ℝ} {C : ℝ} (w : Window η a b C) :
      Integrable (fun r => η r * (ρ r (h • f)-ρ r 0)) := by
    simp only [mul_sub]
    exact (w.integrable (l.rising _).mono).sub (w.integrable (l.rising _).mono)
  rw [variation,variation,variation,← mul_sub,← integral_sub (hi w₁) (hi w₂)]
  simp only [Pi.sub_apply,sub_mul]

theorem OrderedLayer.signed (l : OrderedLayer ρ B) (hab : a < b)
    (hm : Moves ρ a b) (ht : ∀ r c f, ρ r (turned c f) = ρ r f)
    (hg : ∀ η K, Window η a b K → GapSuper ρ η)
    (hη : ContDiff ℝ 1 η) (hs : tsupport η ⊆ Ioo a b)
    (μ : Measure Circle) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (f : C(Circle, ℝ)) :
    Tendsto (fun h => variation ρ η h f) (𝓝[>] 0)
      (𝓝 ((-∫ r, deriv η r * ρ r 0) * ∫ z, f z ∂μ)) := by
  obtain ⟨F,G,rfl,hF,hs₁,hn₁,hG,hs₂,hn₂⟩ := split_test hη hs
  obtain ⟨K,w₁⟩ := window hab hF.continuous hs₁ hn₁
  obtain ⟨L,w₂⟩ := window hab hG.continuous hs₂ hn₂
  have hf := (l.quotient w₁ hF hm (hg _ _ w₁) ht).tendsto μ f
  have hu := (l.quotient w₂ hG hm (hg _ _ w₂) ht).tendsto μ f
  have h₁ := integrable hF.continuous_deriv_one w₁.compact.deriv (l.rising 0).mono
  have h₂ := integrable hG.continuous_deriv_one w₂.compact.deriv (l.rising 0).mono
  have he : (∫ r, deriv (F-G) r * ρ r 0) =
      (∫ r, deriv F r * ρ r 0) - ∫ r, deriv G r * ρ r 0 := by
    rw [← integral_sub h₁ h₂]
    refine integral_congr_ae (.of_forall fun r => ?_)
    dsimp only
    rw [deriv_sub (hF.differentiable one_ne_zero r) (hG.differentiable one_ne_zero r),sub_mul]
  rw [he,show ∀ u v w : ℝ, -(u-v)*w = -u*w - -v*w from fun u v w => by ring]
  exact (hf.sub hu).congr (fun h => (variation_sub l w₁ w₂ h f).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average
