module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Tensor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Definition

/-! # Uniform vacuum factorization against a finite remote projection partition -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open Filter
open scoped InnerProductSpace
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open Lower.Contact (openSquare)
open Lower.Splitting (Product rep)

theorem Spatial.of_split {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : Set ℂ → VonNeumannAlgebra H}
    (h : ∀ {D E : Set ℂ}, IsOpen D → D.Nonempty → IsOpen E → Bornology.IsBounded E → closure D ⊆ E →
      ∃ e : H ≃ₗᵢ[ℂ] Product H, ∀ a ∈ M D, ∀ b ∈ (M E).commutant,
        ∀ x, e (a (b x)) = rep a b (e x)) : Spatial M := h

/-- The vacuum error for bounded local readings paired with a distant
orthogonal resolution of the identity tends to zero uniformly in both families. -/
theorem remote_pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    (hΩ : ‖Ω‖ = 1) (hg : Generated M)
    (hir : ∀ A ∈ (M Set.univ).commutant, ∃ c : ℂ, A = c • (1 : H →L[ℂ] H))
    (ht : Spatial M)
    {D : Set ℂ} (ho : IsOpen D) (hn : D.Nonempty) (hb : Bornology.IsBounded D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ {ι : Type} [Fintype ι] (p : ι → H →L[ℂ] H),
      (∀ i, p i ∈ (M (openSquare 0 r)).commutant) →
      (∀ i, IsStarProjection (p i)) → (∀ i j, i ≠ j → p i * p j = 0) →
      (∑ i, p i) = 1 → ∀ A : ι → H →L[ℂ] H, (∀ i, A i ∈ M D) → (∀ i, ‖A i‖ ≤ 1) →
      ‖∑ i, (⟪Ω,p i (A i Ω)⟫_ℂ - (‖p i Ω‖ : ℂ)^2 * ⟪Ω,A i Ω⟫_ℂ)‖ ≤ ε := by
  obtain ⟨R,hR⟩ := hb.closure.subset_ball (0 : ℂ)
  unfold Spatial at ht
  obtain ⟨e,he⟩ := ht ho hn Metric.isOpen_ball Metric.isBounded_ball hR
  refine remote_tensor hΩ hg hir e (subset_closure.trans hR) he ?_ hε
  filter_upwards [eventually_ge_atTop R] with r hr z hz
  have hz' : ‖z‖ < R := by simpa only [Metric.mem_ball,dist_zero_right] using hz
  exact ⟨by simpa only [Complex.zero_re,sub_zero] using
    ((Complex.abs_re_le_norm z).trans_lt hz').trans_le hr,
    by simpa only [Complex.zero_im,sub_zero] using
    ((Complex.abs_im_le_norm z).trans_lt hz').trans_le hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
