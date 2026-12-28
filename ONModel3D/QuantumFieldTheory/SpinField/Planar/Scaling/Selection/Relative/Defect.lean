module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Motion

/-! Compute the skew entry of the paired Jacobian by moving a
single application of the original report channel between the two
marked slots. The identity holds before any arc is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Reference Module MvPowerSeries
open UniqueCFT.Rigidity.Arc (QuotientRing Jet complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing

variable {A ι : Type} [Fintype A] {c M : ℕ}
    {K : Channel c A} {p : Pattern A → MvPowerSeries ι ℝ} {F : ι → MvPowerSeries ι ℝ}

namespace Kernel

variable (H : Kernel A (QuotientRing ι F M))

def gram (p : Pattern A → MvPowerSeries ι ℝ) (i j : ι) :=
  H.pair (read F M ∘ p) (tangent p F M i) (tangent p F M j)

def defect (K : Channel c A) (p : Pattern A → MvPowerSeries ι ℝ) (i j : ι) :=
  H.pair (read F M ∘ p) (tangent p F M i) (update K _ (tangent p F M j)) -
    H.pair (read F M ∘ p) (update K _ (tangent p F M i)) (tangent p F M j)

def lift (p : Pattern A → MvPowerSeries ι ℝ) (i j : ι) :=
  complexLift F M (H.gram p i j)

theorem constant_lift (hz : ∀ i, constantCoeff (F i) = 0)
    (p : Pattern A → MvPowerSeries ι ℝ) (i j : ι) :
    constantCoeff (H.lift p i j) =
      ((H.changeRing (residue F M hz).toRingHom).pair (origin ι ∘ p)
        (origin ι ∘ variation p i) (origin ι ∘ variation p j) : ℝ) := by
  rw [lift,lift_constant F M hz,gram]
  exact congrArg Complex.ofReal (H.map_pair (residue F M hz).toRingHom _ _ _)

variable [Fintype ι]

private theorem product (h : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    (i j : ι) :
    (∑ l, H.gram p i l * read F M (pderiv j (F l))) =
      H.pair (read F M ∘ p) (tangent p F M i) (update K _ (tangent p F M j)) -
        H.gram p i j := by
  rw [gram,← map_sub,h.transport hz,map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

theorem defect_eq (h : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    (i j : ι) :
    (∑ l, H.gram p i l * read F M (pderiv j (F l))) -
      (∑ l, H.gram p j l * read F M (pderiv i (F l))) = H.defect K p i j := by
  rw [H.product h hz,H.product h hz,defect,H.pair_swap _ (update K _ _)]
  have hs : H.gram p i j = H.gram p j i := H.pair_swap _ _ _
  rw [hs,sub_sub_sub_cancel_right]

theorem skew (h : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    {n : ℕ} (hn : n ≤ M) (φ : MvPowerSeries ι ℂ →ₐ[ℂ] Jet ℂ n)
    (hl : IsLocalHom φ) (hf : ∀ i, φ (complexSeries ι (F i)) = 0) (i j : ι) :
    φ (skewDerivative (H.lift p) (fun k => complexSeries ι (F k)) i j) =
      (evaluate F M φ hn hl hf (H.defect K p i j)).val := by
  rw [evaluate_val,← H.defect_eq h hz,skewDerivative]
  simp only [lift,map_sub,map_sum,map_mul,arc_lift F M φ hn hl hf,
    complexSeries_pderiv,arc_read F M φ hn hl hf]

end Kernel
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
