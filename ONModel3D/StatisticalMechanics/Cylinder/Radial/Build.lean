module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Frame
import Mathlib.Tactic

/-! Pass from the pointwise resistance comparison to a frame with integrable translated tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open FixedCenter.Large.Spectrum (step)

namespace Weight

variable {Ω T : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] [Fintype T] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem selected {P : Ω → T → T} {w : Ω → T → ℝ}
    (hP : ∀ i j, MeasurableSet {σ | P σ i = j}) (hw : Continuous w)
    (i : T) (g : Ω → ℝ) (hg : Continuous g) :
    Integrable (fun σ => g σ * w σ (P σ i)) μ := by
  classical
  have hi (j : T) (_ : j ∈ univ) :
      Integrable ({σ | P σ i = j}.indicator fun σ => g σ * w σ j) μ :=
    ((hg.mul ((continuous_apply j).comp hw)).integrable_of_hasCompactSupport
      (.of_compactSpace _)).indicator (hP i j)
  refine (integrable_finsetSum _ hi).congr (.of_forall fun σ => ?_)
  simp [Set.indicator]

variable [AddCommGroup T] {p : Site →+ T} {h β C K : ℝ}

theorem price_le {D m w : T → ℝ} {P : T → T} (hD : ∀ i, 0 < D i)
    {v : T → ℝ} (hv : ∀ i,
      v i ^ 2 ≤ (m i * (w i - w (P i))) ^ 2 + h * w (P i) ^ 2 +
        ∑ j, (w (P i) - w (P (i + step p j))) ^ 2) :
    ∑ i, v i ^ 2 / D i ≤ price h p m D P w :=
  sum_le_sum fun i _ => div_le_div_of_nonneg_right (hv i) (hD i).le

theorem realize {w m : Ω → T → ℝ} {M : Ω → T → T → ℝ}
    (hR : Resistance μ β h p m M K) (hK : 0 < K) (hC : K ≤ C)
    (hh : 1 ≤ h * Fintype.card T) (hw : Continuous w)
    (hi : Integrable (fun σ => energy β h p (m σ) (M σ) (w σ)) μ) :
    ∃ F : Frame μ p h C (∫ σ, energy β h p (m σ) (M σ) (w σ) ∂μ),
      ∀ᵐ σ ∂μ, ∑ i, (m σ i * (w σ i - F.U σ i)) ^ 2 / F.D σ i ≤ F.G σ := by
  obtain ⟨D,P,hD,-,hdi,hde,hP,hb⟩ := hR
  let E (σ : Ω) := energy β h p (m σ) (M σ) (w σ)
  let G (σ : Ω) := K * E σ
  let U (σ : Ω) (i : T) := w σ (P σ i)
  have hh' : 0 < h := pos_of_mul_pos_left (zero_lt_one.trans_le hh) (Nat.cast_nonneg _)
  have hn : 0 ≤ ∫ σ, E σ ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hb] with σ hσ
    change 0 ≤ E σ
    apply le_of_mul_le_mul_left _ hK
    rw [mul_zero]
    refine le_trans ?_ (hσ (w σ))
    exact sum_nonneg fun i _ => div_nonneg (by positivity) (hD σ i).le
  have he : (∫ σ, G σ ∂μ) ≤ C * ∫ σ, E σ ∂μ := by
    unfold G
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_right hC hn

  refine ⟨⟨U,D,G,hK.trans_le hC,hn,hh,selected (P := P) (w := w) hP hw,hD,hdi,
    fun i => (hde i).trans hC,hi.const_mul K,he,?_,?_⟩,?_⟩
  · filter_upwards [hb] with σ hσ
    refine le_trans (price_le (hD σ) ?_) (hσ (w σ))
    intro i
    rw [mul_pow, Real.sq_sqrt hh'.le]
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _))
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
  · intro j
    filter_upwards [hb] with σ hσ
    refine le_trans (price_le (hD σ) ?_) (hσ (w σ))
    intro i
    exact le_trans (single_le_sum (f := fun j =>
      (w σ (P σ i) - w σ (P σ (i + step p j))) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)) (le_add_of_nonneg_left (by positivity))
  · filter_upwards [hb] with σ hσ
    refine le_trans (price_le (hD σ) ?_) (hσ (w σ))
    intro i
    exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))

end Weight


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
