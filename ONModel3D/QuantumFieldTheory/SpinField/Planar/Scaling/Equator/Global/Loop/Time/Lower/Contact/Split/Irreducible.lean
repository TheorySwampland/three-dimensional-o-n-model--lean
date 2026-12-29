module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Correlation
public import UniqueCFT.Entropy.Pulse.Net
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-! Vanishing distant covariance forces the global planar commutant to be scalar. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open Filter Set UniqueCFT.Entropy UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Net)
open Light Light.Ultra Light.Recover
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {Ω : H}

private theorem scalar_of_variance (hΩ : ‖Ω‖ = 1) {a : H →L[ℂ] H}
    (hc : Cyclic (planeNet N univ) Ω) (ha : a ∈ (planeNet N univ).commutant)
    (hzero : variance Ω a = 0) : ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
  let c := ⟪Ω,a Ω⟫_ℂ
  have hn : ⟪Ω,Ω⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K,hΩ]
  have hordinary : ⟪a Ω,a Ω - c • Ω⟫_ℂ = 0 := by
    simpa only [variance,inner_sub_right,inner_smul_right,c,mul_comm] using hzero
  have hground : ⟪Ω,a Ω - c • Ω⟫_ℂ = 0 := by
    rw [inner_sub_right,inner_smul_right,hn,mul_one,sub_self]
  have hvec : a Ω = c • Ω := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left,inner_smul_left,hordinary,hground,mul_zero,sub_self]
  refine ⟨c,hc.ext ha ((planeNet N univ).commutant.toStarSubalgebra.smul_mem (one_mem _) c)
    fun _ _ => ?_⟩
  rw [hvec,smul_apply,one_apply_eq_self]

/-- Arbitrarily small finite covariance on two local realizations of the
same vacuum implies irreducibility of the full planar algebra. -/
theorem irreducible_of_localized {V : Ultrafilter Index} {l : Filter ℕ}
    (hΩ : ‖Ω‖ = 1) (hc : Cyclic (planeNet N univ) Ω) (ho : Notch.Outer (planeNet N))
    (hV : (V : Filter Index) ≤ mesh l)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (A B : Set ℂ) (P Q : Patch) (W : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer),
      IsOpen A ∧ A.Nonempty ∧ IsOpen B ∧ B.Nonempty ∧
      (∀ᶠ i : Index in V, P i.1 i.2.1 ∪ Q i.1 i.2.1 ⊆ Plane.layer i.2.1) ∧
      W Ω = vector V Wave.state ∧ Localized V W P (planeNet N A) ∧
      Localized V W (P.remove Q) (planeNet N B) ∧ CovBound V P Q ε) :
    ∀ a ∈ (planeNet N univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
  let D := (planeNet N univ).commutant
  have hunitary (a : H →L[ℂ] H) (ha : a ∈ D) (hu : a ∈ unitary (H →L[ℂ] H)) :
      ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
    apply scalar_of_variance hΩ hc ha
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    by_contra! hpos
    obtain ⟨A,B,P,Q,W,hAo,hAn,hBo,hBn,hFit,hW,hA,hB,hsmall⟩ := h _ (half_pos hpos)
    exact (variance_le hFit hV hW hA hB (commutant_le_open ho hAo hAn ha)
      (commutant_le_open ho hBo hBn ha) hu hsmall).not_gt (half_lt_self hpos)
  let S := Submodule.span ℂ ({1} : Set (H →L[ℂ] H))
  have hclosed : IsClosed (D.toStarSubalgebra : Set (H →L[ℂ] H)) := by
    rw [VonNeumannAlgebra.coe_toStarSubalgebra,← D.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  let localAlgebra := StarSubalgebra.cstarAlgebra D.toStarSubalgebra (h_closed := hclosed)
  have hspan : Submodule.span ℂ (unitary D.toStarSubalgebra : Set D.toStarSubalgebra) ≤
      S.comap D.toStarSubalgebra.subtype.toLinearMap := by
    apply Submodule.span_le.mpr
    intro a ha
    obtain ⟨c,hc'⟩ := hunitary a a.property (Unitary.map_mem D.toStarSubalgebra.subtype ha)
    exact Submodule.mem_span_singleton.mpr ⟨c,hc'.symm⟩
  intro a ha
  have hmem : (⟨a,ha⟩ : D.toStarSubalgebra) ∈
      Submodule.span ℂ (unitary D.toStarSubalgebra : Set D.toStarSubalgebra) := by
    rw [@CStarAlgebra.span_unitary (↥D.toStarSubalgebra) localAlgebra]
    trivial
  obtain ⟨c,hc'⟩ := Submodule.mem_span_singleton.mp (show a ∈ S from hspan hmem)
  exact ⟨c,hc'.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
