module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Detector.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scalar.Polynomial

/-! Anchor the ordinary pairing at real spin measurements. Positive
orders are read by centered polynomials of the word probabilities.
Symmetrization at finite refinement does not change the limiting
pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Detector

open Module Filter MvPowerSeries Reference
open UniqueCFT.Rigidity.Arc (QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (origin residue read)
open scoped Topology

variable {A ι : Type} [MeasurableSpace A]
    (q : Letters A) (p : Pattern A → MvPowerSeries ι ℝ)
    (F : ι → MvPowerSeries ι ℝ) (M : ℕ)

def corrected (X : ℝ) (P : Scalar.Probe A) : QuotientRing ι F M :=
  algebraMap ℝ (QuotientRing ι F M) X + (Scalar.evaluate p F M P -
    algebraMap ℝ (QuotientRing ι F M) (MvPolynomial.aeval (frequency q) P))

def anchor (X : ι → ι → ℝ) (P : ι → ι → Scalar.Probe A) (i j : ι) :=
  algebraMap ℝ (QuotientRing ι F M) ((2 : ℝ)⁻¹) *
    (corrected q p F M (X i j) (P i j) + corrected q p F M (X j i) (P j i))

theorem anchor_swap (X : ι → ι → ℝ) (P : ι → ι → Scalar.Probe A) (i j : ι) :
    anchor q p F M X P i j = anchor q p F M X P j i := by
  rw [anchor,anchor,add_comm]

variable (hz : ∀ i, constantCoeff (F i) = 0) (hp : ∀ x, constantCoeff (p x) = frequency q x)

include hp in
theorem anchor_base (X : ι → ι → ℝ) (P : ι → ι → Scalar.Probe A) (i j : ι) :
    residue F M hz (anchor q p F M X P i j) = (2 : ℝ)⁻¹ * (X i j + X j i) := by
  simp only [anchor,corrected,map_mul,map_add,map_sub,AlgHom.commutes,
    Scalar.evaluate_base p F M hz q hp,Algebra.algebraMap_self_apply,sub_self,add_zero]

variable [Fintype A]

include hp in
theorem ordinary (H : Kernel A (QuotientRing ι F M)) (i j : ι) :
    (H.changeRing (residue F M hz).toRingHom).pair (frequency q)
        (origin ι ∘ variation p i) (origin ι ∘ variation p j) =
      residue F M hz (H.gram p i j) := by
  rw [show frequency q = origin ι ∘ p from (funext hp).symm]
  exact (H.map_pair (residue F M hz).toRingHom (read F M ∘ p)
    (tangent p F M i) (tangent p F M j)).symm

theorem symmetry_limit {X : ℕ → ι → ι → ℝ} {B : ι → ι → ℝ}
    (hs : ∀ i j, B i j = B j i)
    (ht : ∀ i j, Tendsto (fun s => X s i j) atTop (𝓝 (B i j))) (i j : ι) :
    Tendsto (fun s => (2 : ℝ)⁻¹ * (X s i j + X s j i) - X s i j) atTop (𝓝 0) := by
  have he := (((ht i j).add (ht j i)).const_mul ((2:ℝ)⁻¹)).sub (ht i j)
  rwa [hs j i,← two_mul,inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0),sub_self] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Detector
end
