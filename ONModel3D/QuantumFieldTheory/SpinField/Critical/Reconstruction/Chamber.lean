module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.OrderedKernel

/-! Mixed version of OSReconstruction's compact Euclidean chart
identity. The order permutation is applied to the component list as
well as to the spacetime variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom

variable {N : ℕ+} {M : MomentFamily N} {D : Reduced N}

theorem OrderedRecovery.chamber (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (k : ℕ) (l : Fin (k+1) → Fin N) (i : OSIIEuclideanOrderIndex 2 k)
    (f : Test 2 (k+1)) (hc : HasCompactSupport ⇑f)
    (hs : ∀ x ∈ tsupport ⇑f, x ∈ osiiEuclideanOrderRegion i) :
    (∫ x : Config 2 (k+1), (D.data k (l ∘ i.2)).euclideanOrderKernel i x * f x) =
      M (k+1) l f := by
  let Q := i.1.val
  have hQ : Q.transpose * Q = 1 := i.1.property.1
  let σ := i.2
  let ep := (LinearEquiv.funCongrLeft ℝ (Point 2) σ.symm).toContinuousLinearEquiv
  let er := osiiEuclideanRotateNPointCLE (n := k+1) Q hQ
  let e := er.trans ep
  let T := osiiEuclideanOrderAction i
  let p := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ep f
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ er p
  have hTe (x : Config 2 (k+1)) : T (e x) = x := by
    change (fun j => Q.mulVec (Q.transpose.mulVec (x (σ.symm (σ j))))) = x
    simp [Matrix.mulVec_mulVec,mul_eq_one_comm.mpr hQ]
  have heT (x : Config 2 (k+1)) : e (T x) = x := by
    change (fun j => Q.transpose.mulVec (Q.mulVec (x (σ (σ.symm j))))) = x
    simp [Matrix.mulVec_mulVec,hQ]
  have hgc : HasCompactSupport ⇑g := hc.comp_homeomorph e.toHomeomorph
  have hgs (x : Config 2 (k+1)) (hx : x ∈ tsupport ⇑g) :
      OSIIChapterV.reducedTimeProjectionCLM 2 k x ∈ section43TimeStrictPositiveRegion k := by
    have hh := hs (e x) (tsupport_comp_subset_preimage ⇑f e.continuous hx)
    change OSIIChapterV.reducedTimeProjectionCLM 2 k (T (e x)) ∈
      section43TimeStrictPositiveRegion k at hh
    rwa [hTe] at hh
  have hm : M (k+1) (l ∘ σ) g = M (k+1) l f := by
    have hrot : M (k+1) (l ∘ σ) p = M (k+1) (l ∘ σ) g := by
      apply hos.euclidean _ _ Q 0 hQ
      intro x
      simp only [add_zero]
      change p x = p (fun j => Q.transpose.mulVec (Q.mulVec (x j)))
      simp [Matrix.mulVec_mulVec,hQ]
    rw [← hrot,hos.symmetric _ (l ∘ σ) σ.symm f p (fun _ => rfl)]
    simp [Function.comp_def]
  let A (x : Config 2 (k+1)) := (D.data k (l ∘ σ)).kernel
    (fun j => wickRotatePoint (BHW.reducedDiffMapReal (k+1) 2 x j)) * g x
  calc
    _ = ∫ x : Config 2 (k+1), A (T x) := by
      apply integral_congr_ae
      filter_upwards with x
      have hg : g (T x) = f x := congrArg f (heT x)
      simp only [A,hg]
      rfl
    _ = ∫ x : Config 2 (k+1), A (fun j => Q.mulVec (x j)) :=
      BHW.integral_perm_eq_self σ (fun x => A (fun j => Q.mulVec (x j)))
    _ = ∫ x : Config 2 (k+1), A x := integral_orthogonal_eq_self Q hQ A
    _ = M (k+1) (l ∘ σ) g := he.chronological hos k (l ∘ σ) g hgc hgs
    _ = _ := hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
end
