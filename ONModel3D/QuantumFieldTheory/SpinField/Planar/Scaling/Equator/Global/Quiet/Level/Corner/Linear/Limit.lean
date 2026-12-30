module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Binary
public import UniqueCFT.Entropy.WordTest
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score

/-! Relative entropy on approximating algebras. For a part of a
mixture, recovery on the mixture vector already suffices. This keeps
the same approximating sequence after adjoining a fixed algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Linear

open Filter MeasureTheory Set
open Level.Relative
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z Ω : H} {p q s t : ℝ}

variable {S : ℕ → VonNeumannAlgebra H}

/-- Approximation of the two vector evaluations in a relative entropy test. -/
structure Recovers (S : ℕ → VonNeumannAlgebra H) (M : VonNeumannAlgebra H) (x Ω : H) : Prop where
  subset : ∀ n, S n ≤ M
  test : ∀ a ∈ M, ∃ b : ℕ → H →L[ℂ] H, (∀ n, b n ∈ S n) ∧
    Tendsto (fun n => b n x) atTop (𝓝 (a x)) ∧
    Tendsto (fun n => star (b n) Ω) atTop (𝓝 (star a Ω))

theorem recovers (h : Matrices atTop S M) (x Ω : H) : Recovers S M x Ω := by
  refine ⟨h.subset,fun a ha => ?_⟩
  obtain ⟨b,_,hb,_,hh⟩ := h.recover _ ha
  exact ⟨b,hb,(hh x).1,(hh Ω).2⟩

theorem BinaryMix.recovers (h : BinaryMix M p q x y Ω) (hs : Inner Ω S M) :
    Recovers S M x Ω := by
  refine ⟨hs.subset,fun a ha => ?_⟩
  obtain ⟨b,hb,hb₁,hb₂⟩ := hs.approx _ ha
  refine ⟨b,hb,?_,hb₂⟩
  rw [tendsto_iff_dist_tendsto_zero] at hb₁ ⊢
  have ht : Tendsto (fun n => Real.sqrt (dist (b n Ω) (a Ω) ^ 2 / p)) atTop (𝓝 0) := by
    simpa using ((hb₁.pow 2).div_const p).sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) fun n => ?_
  rw [← Real.sqrt_sq (show 0 ≤ dist (b n x) (a x) from dist_nonneg)]
  refine Real.sqrt_le_sqrt ((le_div_iff₀' h.left).mpr ?_)
  simpa only [sub_apply,dist_eq_norm] using
    h.bound (sub_mem (hs.subset n (hb n)) ha)

private theorem Recovers.score_tendsto (h : Recovers S M x Ω) (ht : 0 < t) :
    Tendsto (fun n => score (S n) (expect x) (expect Ω) t) atTop
      (𝓝 (score M (expect x) (expect Ω) t)) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr =>
    Eventually.of_forall fun n => (score_mono (h.subset n) x Ω ht).trans_lt hr⟩
  obtain ⟨a,ha⟩ := exists_lt_of_lt_ciSup hr
  obtain ⟨b,hb,hb₁,hb₂⟩ := h.test _ a.property
  rw [score_term] at ha
  have he : Tendsto (fun n => 2 * (⟪x,b n x⟫_ℂ).re -
      (t * ‖b n x‖ ^ 2 + ‖star (b n) Ω‖ ^ 2)) atTop
      (𝓝 (2 * (⟪x,a.val x⟫_ℂ).re - (t * ‖a.val x‖ ^ 2 + ‖star a.val Ω‖ ^ 2))) :=
    (((Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner hb₁)).const_mul 2).sub
      (((hb₁.norm.pow 2).const_mul t).add (hb₂.norm.pow 2))
  filter_upwards [he.eventually_const_lt ha] with n hn
  refine hn.trans_le (le_ciSup_of_le (bounded (S n) x Ω ht) ⟨_,hb n⟩ ?_)
  rw [score_term]

theorem Recovers.cost_tendsto (h : Recovers S M x Ω) (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1)
    (hi : FiniteAt M x Ω) :
    Tendsto (fun n => cost (S n) x Ω) atTop (𝓝 (cost M x Ω)) := by
  apply tendsto_integral_of_dominated_convergence
    (F := fun n => integrand (score (S n) (expect x) (expect Ω)))
    (f := integrand (score M (expect x) (expect Ω)))
    (integrand (score M (expect x) (expect Ω))) _ hi
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (integrand_nonneg _ hx hΩ ht)]
    exact sub_le_sub_right (score_mono (h.subset n) x Ω ht) _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (h.score_tendsto ht).sub_const _
  · exact fun n => (integrable_mono (h.subset n) hx hΩ hi).aestronglyMeasurable

theorem BinaryMix.tendsto (h : BinaryMix M p q x y Ω) (hs : Inner Ω S M) :
    Tendsto (fun n => cost (S n) x Ω) atTop (𝓝 (cost M x Ω)) :=
  (h.recovers hs).cost_tendsto h.first h.unit h.finite.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Linear
