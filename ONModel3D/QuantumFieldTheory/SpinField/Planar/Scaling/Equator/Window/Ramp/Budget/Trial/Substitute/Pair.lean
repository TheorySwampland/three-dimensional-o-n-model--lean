module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Joint
import Mathlib.Tactic.Positivity

/-! Fisher price of a pair of overlapping Gaussian tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Entry old localH labels)
open Shell.Fisher (factor)
open Bridge (tags Limited)

variable {ν : Channel.State} {U Λ S T P L : Finset Site} {D K : Finset White.Tag}
    {A : Finset Magnetic.Tag} {F G B H : Finset Entry}
    {X M E C γ Z p e b : ℝ} {R : ℕ}

private theorem price_mono {Y : Panel} (a : Bridge.Calibration ν E C γ)
    (hx : 0 < X) (hz : 0 ≤ Z) (hm : 0 ≤ M) (ht : Y.support ⊆ T) (R : ℕ) :
    Y.support.card * (Z / X) * (factor E C γ * (1+M) *
      (boxSum ν R / ((R:ℝ)+1)^3)) ≤
    T.card * (Z / X) * (factor E C γ * (1+M) *
      (boxSum ν R / ((R:ℝ)+1)^3)) := by
  have h₁ := Shell.Fisher.factor_pos a
  have h₂ := NonGaussian.Threshold.boxSum_pos a.free R
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card ht)) (by positivity)) (by positivity)

private theorem covers (Y : Panel) (hd : ∀ j ∈ D, j.1 ∈ U) (hy : tags Y ⊆ D) :
    Y.support ⊆ U := fun _ h => hd _ (hy (mem_image_of_mem (fun x => (x,Y.weight x)) h))

namespace Comparison

/-- Full-lattice price for restoring both precision panels at T. -/
theorem pair_full (a : Bridge.Calibration ν E C γ) (Y₀ Y₁ : Panel)
    (s : Comparison (localH ν X U) (old (truth P)) (labels (White.labels L (remain Y₀ Y₁ T)) A)
      F B H p e)
    (hp : 0 ≤ p) (hu : p ≤ 1)
    (hg : Generated S (remain Y₀ Y₁ T)
      (old (truth P) ∪ (labels (White.labels L (remain Y₀ Y₁ T)) A ∪ F)))
    (hx : 0 < X) (hz : 0 ≤ Z) (hm : 0 ≤ M) (hr : Z / X ≤ M / boxSum ν R)
    (hd : ∀ j ∈ tags Y₀ ∪ tags Y₁, j.1 ∈ U)
    (hv : Limited (tags Y₀ ∪ tags Y₁) Z) (hs : S ⊆ U)
    (ht : ∀ x ∈ T, Disjoint S (move x (box R))) :
    Comparison (localH ν X U) (old (truth P)) (labels (White.labels L (tags Y₀ ∪ tags Y₁)) A)
      F B H p (e + 2 * (T.card * (Z / X) * (factor E C γ * (1+M) *
        (boxSum ν R / ((R:ℝ)+1)^3)))) := by
  apply s.pair Y₀ Y₁ (Magnetic.submodular (resamplesWindow_of_gibbs (free_isGibbs a.free) U) X)
    hp hu hg
  intro K Y hk he hy h
  obtain ⟨hk₀,hk₁⟩ := union_subset_iff.mp hk
  have hi := h.inside hs (fun j hj => hd j (hk₀ hj))
  have hi' : Magnetic.Inside U (old Y.read) :=
    Magnetic.inside_old.mpr (by rw [sites_read]; exact covers Y hd hk₁)
  rw [Magnetic.local_cmi ν X (hi.mono subset_union_left) (hi.mono subset_union_right) hi']
  exact (full a Y hx hz hm hr (weight_bound Y hv hk₁) (limited_subset hv hk₀)
    he h (fun x hx' => ht x (hy hx'))).trans (price_mono a hx hz hm hy R)

/-- Price in a resampled region of an ambient finite volume. -/
theorem pair_finite (a : Bridge.Calibration ν E C γ) (σ : SpinConfiguration 2)
    (hν : ResamplesWindow betaChi U (volumeLaw betaChi Λ 0 σ)) (hΛ : U ⊆ Λ) (Y₀ Y₁ : Panel)
    (s : Comparison (localH (volumeLaw betaChi Λ 0 σ) X U) (old (truth P))
      (labels (White.labels L (remain Y₀ Y₁ T)) A) F B H p e)
    (hp : 0 ≤ p) (hu : p ≤ 1)
    (hg : Generated S (remain Y₀ Y₁ T)
      (old (truth P) ∪ (labels (White.labels L (remain Y₀ Y₁ T)) A ∪ F)))
    (hx : 0 < X) (hz : 0 ≤ Z) (hm : 0 ≤ M) (hr : Z / X ≤ M / boxSum ν R)
    (hd : ∀ j ∈ tags Y₀ ∪ tags Y₁, j.1 ∈ U)
    (hv : Limited (tags Y₀ ∪ tags Y₁) Z) (hs : S ⊆ U)
    (hc : ∀ x ∈ T, move x (box (R+1)) ⊆ Λ)
    (ht : ∀ x ∈ T, Disjoint S (move x (box R))) :
    Comparison (localH (volumeLaw betaChi Λ 0 σ) X U) (old (truth P))
      (labels (White.labels L (tags Y₀ ∪ tags Y₁)) A)
      F B H p (e + 2 * (T.card * (Z / X) * (factor E C γ * (1+M) *
        (boxSum ν R / ((R:ℝ)+1)^3)))) := by
  apply s.pair Y₀ Y₁ (Magnetic.submodular hν X) hp hu hg
  intro K Y hk he hy h
  obtain ⟨hk₀,hk₁⟩ := union_subset_iff.mp hk
  exact (finite a σ hν Y hΛ hx hz hm hr (fun j hj => hd j (hk₀ hj))
    ⟨covers Y hd hk₁, weight_bound Y hv hk₁⟩ (limited_subset hv hk₀)
    he hs h (fun x hx' => hc x (hy hx')) (fun x hx' => ht x (hy hx'))).trans
      (price_mono a hx hz hm hy R)

end Comparison

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
