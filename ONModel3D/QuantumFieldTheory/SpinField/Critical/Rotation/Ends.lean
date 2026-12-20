module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.AngularTail
public import NonzeroQFT.AngularPhysicalBounds

/-! The preceding even order controls both endpoint words throughout the
strip. The outer links and the insertions only enter later, so neither the
height nor the cutoff changes this pair of holomorphic curves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Set
open scoped InnerProductSpace ComplexConjugate
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror planeConfigRotation AngularOrderedSplit angularLinkDelay
    angularLinkDelay_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (AngularPhysicalMargin)

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {i j : Fin 3} {k : ℕ}
  {h : Reflected M (coordinateFieldMirror i)} {w γ α t : ℝ}

/-- Two holomorphic endpoints with the same norm bound and real width. -/
structure Ends (V : PointFamily h K) (j : Fin 3) (D : AngularOrderedSplit k)
    (a : Fin (2*k+2) → Fin N) (w : ℝ) where
  L : ℂ → h.gram.Space
  R : ℂ → h.gram.Space
  C : ℝ
  bound : 1 ≤ C
  left : ∀ z : ℂ, |z.re| < w → DifferentiableAt ℂ L z ∧ ‖L z‖ ≤ C
  right : ∀ z : ℂ, |z.re| < w → DifferentiableAt ℂ R z ∧ ‖R z‖ ≤ C
  left_real : ∀ x : ℝ, |x| < w → L x = V.vector k (leftLabels a) (D.leftAt i j x)
  right_real : ∀ x : ℝ, |x| < w → R x = V.vector k (rightLabels a) (D.rightAt i j x)

theorem PointFamily.ends (V : PointFamily h K) (hd : ChartDensity M K)
    (hi : PlaneInvariant K (2*k)) (hij : i ≠ j) (D : AngularOrderedSplit k)
    (a : Fin (2*k+2) → Fin N) (hw : 0 < w) (hγ : 0 < γ)
    (hs : AngularPhysicalMargin D i j (2*w) γ) : Nonempty (Ends V j D a w) := by
  have hL (x : ℝ) (hx : x ∈ Ioo (-(2*w)) (2*w)) :
      Positive i (planeConfigRotation i j hij x D.left) := by
    have hy : -x ∈ Icc (-(2*w)) (2*w) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hh := positive_of_margin hγ (hs _ hy).2.1
    unfold AngularOrderedSplit.leftAt at hh
    rw [neg_neg] at hh
    exact hh
  have hR (x : ℝ) (hx : x ∈ Ioo (-(2*w)) (2*w)) :
      Positive i (planeConfigRotation i j hij x D.right) :=
    positive_of_margin hγ (hs _ (Ioo_subset_Icc_self hx)).2.2.1
  have hl := (V.angleGram hd hi hij (leftLabels a) D.left (by positivity) hL).reverse
  have hr := V.angleGram hd hi hij (rightLabels a) D.right (by positivity) hR
  obtain ⟨L,A,hA,hL',hLr⟩ := hl.bounded_extension hw
  obtain ⟨R,B,_,hR',hRr⟩ := hr.bounded_extension hw
  exact ⟨⟨L,R,max A B,hA.trans (le_max_left _ _),
    fun z hz => ⟨(hL' z hz).1,(hL' z hz).2.trans (le_max_left _ _)⟩,
    fun z hz => ⟨(hR' z hz).1,(hR' z hz).2.trans (le_max_right _ _)⟩,hLr,hRr⟩⟩

variable {V : PointFamily h K} {D : AngularOrderedSplit k} {a : Fin (2*k+2) → Fin N}

theorem Ends.real_pair (E : Ends V j D a w) (hd : ChartDensity M K) (hr : JointMirrors M)
    (hij : i ≠ j) (hγ : 0 < γ) (hs : AngularPhysicalMargin D i j (2*w) γ)
    (ht : 0 < t) (htγ : t ≤ γ) {A : Insertion V} {C q B R : ℝ}
    (hb : AngularEstimate A k γ C q t B) (hR : 0 ≤ R) (hq : q ≤ R^2 / B) (hα : |α| < w) :
    ∃ u v : h.gram.Space,
      (K (2*k+2) a (planeConfigRotation i j hij α (D.reconstruct i)) : ℂ) =
        ⟪u,link h j D t 1 α v⟫_ℂ ∧ ‖u‖ ≤ C * Real.sqrt B ∧ ‖v‖ ≤ C * Real.sqrt B ∧
      ‖A.cutoff (middleLabel a 0) t R ((link h j D t 0 α).adjoint (E.L α)) - u‖ ≤
        Real.sqrt B * Real.exp (-(Real.log 2/2) * Real.exp (R^2/(16*B))) ∧
      ‖A.cutoff (middleLabel a 1) t R (link h j D t 2 α (E.R α)) - v‖ ≤
        Real.sqrt B * Real.exp (-(Real.log 2/2) * Real.exp (R^2/(16*B))) := by
  have hmem : α ∈ Icc (-(2*w)) (2*w) := abs_le.mp (by linarith [abs_nonneg α])
  obtain ⟨hgap,hL,hR',hfold⟩ := hs α hmem
  obtain ⟨hl,hr'⟩ := hfold t htγ
  have hlp := positive_of_margin hγ hl
  have hrp := positive_of_margin hγ hr'
  have hh (p : Fin 3) : angularLinkDelay t p ≤ D.linkAt i j α p i :=
    (angularLinkDelay_le ht.le p).trans (htγ.trans (hgap p))
  obtain ⟨hlb,hlt⟩ := hb (middleLabel a 0) (leftLabels a) _ hlp hl.1
    (fun _ _ h => hl.le_dist h)
  obtain ⟨hrb,hrt⟩ := hb (middleLabel a 1) (rightLabels a) _ hrp hr'.1
    (fun _ _ h => hr'.le_dist h)
  rw [E.left_real α hα,E.right_real α hα,
    V.left_link hr hij D _ (positive_of_margin hγ hL) (hh 0),
    V.right_link hr hij D _ (positive_of_margin hγ hR') (hh 2)]
  exact ⟨_,_,(V.middle hd hr hij D a ht (hh 1) hlp hrp).symm,
    hlb,hrb,hlt R hR hq,hrt R hR hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
