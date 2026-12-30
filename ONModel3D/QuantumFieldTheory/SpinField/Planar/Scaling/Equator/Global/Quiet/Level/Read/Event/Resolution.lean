module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Event.Divergence
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import Mathlib.Tactic.Ring

/-! The divergence decreases upon forgetting a finite label. A
resolution is an equality of forms on the observed algebra, allowing
a measurement on any commuting system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Event

open MeasureTheory Set Corner.Linear
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {x y : H} {ι : Type*} [Fintype ι] {u v : ι → H}

def Resolves (M : VonNeumannAlgebra H) (x : H) (u : ι → H) : Prop :=
  ∀ a ∈ M, expect x a = ∑ i, expect (u i) a

namespace Resolves

theorem mono (h : Resolves N x u) (hl : M ≤ N) : Resolves M x u :=
  fun _ ha => h _ (hl ha)

theorem squared (h : Resolves M x u) {a : H →L[ℂ] H} (ha : a ∈ M) :
    ‖a x‖^2 = ∑ i, ‖a (u i)‖^2 := by
  have he := congrArg Complex.re (h _ (mul_mem (star_mem ha) ha))
  simp only [Complex.re_sum,expect_star_mul] at he
  simp only [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact he

theorem norm (h : Resolves M x u) : ‖x‖^2 = ∑ i, ‖u i‖^2 := by
  simpa only [one_apply_eq_self] using h.squared (one_mem M)

theorem supported (h : Resolves M x u) (i : ι) : Supported M (u i) x := by
  intro a ha hz
  have he : ‖a (u i)‖^2 ≤ ‖a x‖^2 := by
    rw [h.squared ha]
    exact Finset.single_le_sum (f := fun j => ‖a (u j)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  by_contra hn
  rw [hz,norm_zero,zero_pow two_ne_zero] at he
  exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).not_ge he

theorem weights (h : Resolves M x u) {n : ℕ} (S : Spectrum M (Fin n)) (j : Fin n) :
    S.weights x j = ∑ i, S.weights (u i) j := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Spectrum.weights,← Ray.expect_eq]
  exact h _ (S.ray j).mem

theorem total (h : Resolves M x u) (hf : Factor M) :
    ∑ i, divergence M (u i) x = factorEntropy x M - ∑ i, factorEntropy (u i) M := by
  obtain ⟨_,S,hS⟩ := hf.exists_diagonal x
  simp only [fun i => (spectral hf (h.supported i) hS).2,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j => S.weights (u i) j * Real.log (S.weights x j))]
  simp only [← Finset.sum_mul,← h.weights,hS.factor_eq,Spectrum.entropy]
  ring

private theorem score_le (h : Resolves M x u) (h' : Resolves M y v) {t : ℝ} (ht : 0 < t) :
    score M (expect x) (expect y) t ≤ ∑ i, score M (expect (u i)) (expect (v i)) t := by
  refine ciSup_le fun a => ?_
  rw [h _ a.property,h _ (mul_mem (star_mem a.property) a.property),
    h' _ (mul_mem a.property (star_mem a.property))]
  simp only [Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => le_ciSup (Relative.bounded M (u i) (v i) ht) a

theorem joint (h : Resolves M x u) (h' : Resolves M y v) (hf : Factor M)
    (hs : Supported M x y) (hv : ∀ i, Supported M (u i) (v i)) :
    divergence M x y ≤ ∑ i, divergence M (u i) (v i) := by
  have hi (i : ι) := integrable hf (hv i)
  unfold divergence
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_mono_ae (integrable hf hs) (integrable_finsetSum _ fun i _ => hi i) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [difference,Finset.sum_sub_distrib,← Finset.sum_mul,← h.norm]
  exact sub_le_sub (h.score_le h' ht) le_rfl

end Resolves

theorem divergence_mono (hf : Factor M) (hg : Factor N) (hl : M ≤ N)
    (hs : Supported N x y) : divergence M x y ≤ divergence N x y := by
  refine integral_mono_ae (integrable hf (hs.mono hl)) (integrable hg hs) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact sub_le_sub (Relative.score_mono hl x y ht) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Event
end
