module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Ends
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Pair

/-! The labelled angular induction step (10)–(12). The same spectral
threshold and endpoint norm work for all heights. The zero-length
endpoints provide the two-point base case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Set
open scoped ComplexConjugate
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror planeConfigRotation AngularOrderedSplit angularOrderedSplit
    angularOrderedSplit_reconstruct exists_angularOrderedSplit_margin
    angularHeightDelay angularHeightDelay_pos angularHeightDelay_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (AngularPhysicalMargin)

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {μ : FieldLaw N}
  {i j : Fin 3} {k : ℕ} {h : Reflected M (coordinateFieldMirror i)} {V : PointFamily h K}
  {a : Fin (2*k+2) → Fin N} {D : AngularOrderedSplit k} {w γ : ℝ}

theorem Ends.cutoffs (E : Ends V j D a w) (hd : ChartDensity M K) (hm : RepresentsMoments μ M)
    (hr : JointMirrors M) (hg : JointInsertionChainBound μ) (hij : i ≠ j)
    (hw : 0 < w) (hγ : 0 < γ) (hs : AngularPhysicalMargin D i j (2*w) γ) :
    HasCutoffs (fun α => (K (2*k+2) a (planeConfigRotation i j hij α (D.reconstruct i)) : ℂ)) := by
  obtain ⟨A⟩ := V.exists_insertion hd hm hg
  obtain ⟨C,hC,H⟩ := A.angular_estimate hd hm hg
  obtain ⟨L,q,_,_,hL⟩ := H k γ hγ
  have hc : 0 < Real.log 2/2 := half_pos (Real.log_pos (by norm_num))
  refine ⟨w,γ/2,C,E.C,2*L+1,q,Real.log 2/2,hw,half_pos hγ,hC.le,E.bound,hc,?_⟩
  intro b hb
  let t := angularHeightDelay (γ/2) b
  have ht : 0 < t := angularHeightDelay_pos (half_pos hγ) b
  have htγ : t ≤ γ :=
    (angularHeightDelay_le (half_pos hγ).le (by linarith : 0 ≤ b+1)).trans (half_le_self hγ.le)
  obtain ⟨B,hB,hBC,hbnd⟩ := hL t ht
  have hB' := zero_lt_one.trans_le hB
  refine ⟨B,hB',hBC,?_⟩
  intro R hR hq
  let Q := link h j D t
  refine ⟨pair E.L E.R (Q 0) (Q 1) (Q 2)
    (A.cutoff (middleLabel a 0) t R) (A.cutoff (middleLabel a 1) t R),?_⟩
  apply pair.cutoff hB'.le hc (A.norm_cutoff _ _ _ ht hR.le)
    (A.norm_cutoff _ _ _ ht hR.le) _ _ hb
  · intro x hx
    exact E.real_pair hd hr hij hγ hs ht htγ hbnd hR.le hq hx
  · intro z hz
    have hx : z.re ∈ Icc (-(2*w)) (2*w) := abs_le.mp (by linarith [hz.1])
    have hdiff (p : Fin 3) : DifferentiableAt ℂ (Q p) z :=
      link_diff h hij D p z hγ ht.le ((hs z.re hx).1 p) hz.2 (le_refl t)
    exact ⟨(E.left _ (by simpa only [Complex.conj_re] using hz.1)).1,(E.right _ hz.1).1,
      hdiff 0,hdiff 1,hdiff 2⟩
  · intro z hz
    exact ⟨(E.left _ (by simpa only [Complex.conj_re] using hz.1)).2,(E.right _ hz.1).2,
      link_bound h hr _ _ _ _ _,link_bound h hr _ _ _ _ _,link_bound h hr _ _ _ _ _⟩

theorem ChartDensity.sorted (hd : ChartDensity M K) (hm : RepresentsMoments μ M)
    (hr : JointMirrors M) (hg : JointInsertionChainBound μ) :
    ∀ k : ℕ, PlaneInvariant K (2*k) → SortedStrips K (2*k+2) := by
  intro k hi a i j hij x hx
  let D := angularOrderedSplit i x
  obtain ⟨r,γ,hr',hγ,hgap⟩ := exists_angularOrderedSplit_margin hij hx
  have hs : AngularPhysicalMargin D i j (2*(r/2)) γ := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hgap
  let V := points (hr.axis i) hd hm
  obtain ⟨E⟩ := V.ends hd hi hij D a (half_pos hr') hγ hs
  have hh := (E.cutoffs hd hm hr hg hij (half_pos hr') hγ hs).strip
  simpa only [D,angularOrderedSplit_reconstruct] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
