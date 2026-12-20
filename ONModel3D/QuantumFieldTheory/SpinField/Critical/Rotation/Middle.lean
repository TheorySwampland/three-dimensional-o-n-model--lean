module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Chain
public import NonzeroQFT.AngularMiddleGeometry

/-! Real middle pairing in (10). The left block is reflected, each
midpoint has its own component, and the permutation of the two rows is
exactly the geometric ordering permutation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Set
open scoped InnerProductSpace
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror planeConfigRotation planeRotation rotationConfigEquiv_apply
    AngularOrderedSplit angularOrderingIndex angularMiddleIndex angularLinkDelay
    angularMiddleIndex_right_middle angularMiddleIndex_right)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (insertionPointCenters)

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {i j : Fin 3} {k : ℕ}
  {h : Reflected M (coordinateFieldMirror i)} {α t : ℝ}

def leftLabels (a : Fin (2*k+2) → Fin N) (p : Fin k) : Fin N :=
  a (angularOrderingIndex k (.inl p))

def rightLabels (a : Fin (2*k+2) → Fin N) (p : Fin k) : Fin N :=
  a (angularOrderingIndex k (.inr (.inr p)))

def middleLabel (a : Fin (2*k+2) → Fin N) (p : Fin 2) : Fin N :=
  a (angularOrderingIndex k (.inr (.inl p)))

theorem middle_labels (a : Fin (2*k+2) → Fin N) :
    Fin.append (chainLabels (middleLabel a 0) 1 (leftLabels a))
      (chainLabels (middleLabel a 1) 1 (rightLabels a)) = a ∘ angularMiddleIndex k := by
  funext u
  refine Fin.addCases (fun p => ?_) (fun q => ?_) u
  · refine Fin.addCases (fun p => ?_) (fun p => ?_) p
    · obtain rfl := Subsingleton.elim p (0 : Fin 1)
      simp [chainLabels,middleLabel]
    · simp [chainLabels,leftLabels]
  · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · obtain rfl := Subsingleton.elim q (0 : Fin 1)
      simp only [chainLabels,middleLabel,Fin.append_right,Fin.append_left,
        Function.comp_apply,angularMiddleIndex_right_middle]
    · simp only [chainLabels,rightLabels,Fin.append_right,Function.comp_apply,
        angularMiddleIndex_right]

theorem ChartDensity.middle (hd : ChartDensity M K) (ht : Reconstruction.TranslationInvariant M)
    (hij : i ≠ j) (D : AngularOrderedSplit k) (a : Fin (2*k+2) → Fin N)
    (hx : D.middleGramCenters i j α t ∈ chart ((1+k)+(1+k))) :
    K ((1+k)+(1+k)) (a ∘ angularMiddleIndex k) (D.middleGramCenters i j α t) =
      K (2*k+2) a (planeConfigRotation i j hij α (D.reconstruct i)) := by
  let e := angularMiddleIndex k
  let v := D.middleGramAnchor i j α t
  have he := hd.reindex e.symm (a ∘ e) (Vacuum.chart_add v hx)
  rw [Vacuum.chart_translate hd ht _ v hx] at he
  have ha : (a ∘ e) ∘ e.symm = a := funext fun u => by simp
  have hx' : (fun p => D.middleGramCenters i j α t p + v) ∘ e.symm =
      planeConfigRotation i j hij α (D.reconstruct i) := by
    rw [show (fun p => D.middleGramCenters i j α t p + v) = _ from
      D.middleGramCenters_add_anchor_rotate hij α t]
    funext p
    simp [planeConfigRotation,rotationConfigEquiv_apply,e]
  rw [ha,hx'] at he
  exact he.symm

theorem PointFamily.middle (V : PointFamily h K) (hd : ChartDensity M K) (hr : JointMirrors M)
    (hij : i ≠ j) (D : AngularOrderedSplit k) (a : Fin (2*k+2) → Fin N)
    (ht : 0 < t) (hgap : angularLinkDelay t 1 ≤ D.linkAt i j α 1 i)
    (hL : Positive i (D.linkedLeft i j α t)) (hR : Positive i (D.linkedRight i j α t)) :
    ⟪V.vector (k+1) (Fin.cons (middleLabel a 0) (leftLabels a)) (prepend i t (D.linkedLeft i j α t)),
      link h j D t 1 α (V.vector (k+1) (Fin.cons (middleLabel a 1) (rightLabels a))
        (prepend i t (D.linkedRight i j α t)))⟫_ℂ =
      (K (2*k+2) a (planeConfigRotation i j hij α (D.reconstruct i)) : ℂ) := by
  let u : Start N i := ⟨k,leftLabels a,_,hL⟩
  let v : Start N i := ⟨k,rightLabels a,_,hR⟩
  have hl := V.chain_one (middleLabel a 0) t u
  have hr' := V.chain_one (middleLabel a 1) t v
  have hg := D.realLink_time_nonneg i j α t 1 hgap
  have h₁ := hL.chain ht 1
  have h₂ := hR.chain ht 1
  have h₃ := h₂.shift hg
  have he : D.middleGramCenters i j α t =
      mirrorPair i (insertionPointCenters i t 1 (D.linkedLeft i j α t))
        (fun p => insertionPointCenters i t 1 (D.linkedRight i j α t) p +
          D.realLink i j α t 1) := by
    simp only [AngularOrderedSplit.middleGramCenters,mirrorPair,reflect_symm,
      AngularOrderedSplit.realLink_one]
  have hs : D.middleGramCenters i j α t ∈ chart ((1+k)+(1+k)) := he ▸ h₁.pair h₃
  simp only [u,v,chain] at hl hr'
  rw [← hl,← hr',link_real h hij,V.move hr _ hg _ h₂,V.gram _ _ h₁ h₃,middle_labels]
  apply congrArg Complex.ofReal
  have hh := hd.middle h.invariant hij D a hs
  rw [he] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
