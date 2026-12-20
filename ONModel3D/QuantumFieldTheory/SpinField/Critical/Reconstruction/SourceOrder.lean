module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chamber
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVINativeSourcePairing

/-! On the reflected product the first block is in decreasing
chronological order. Its reversal changes the labels in precisely the
order required by the Borchers adjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom

variable {N : ℕ+} {M : MomentFamily N} {D : Reduced N} {n m : ℕ}

def leftOrder (n m : ℕ) : OSIIEuclideanOrderIndex 2 (n+m) :=
  (⟨1,by simp,by simp⟩,section43LeftBlockReversePerm_succRight n m)

theorem leftOrder_action (x : Config 2 (n+(m+1))) :
    osiiEuclideanOrderAction (leftOrder n m) x =
      x ∘ section43LeftBlockReversePerm_succRight n m := by
  change (fun j => (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec
    (x (section43LeftBlockReversePerm_succRight n m j))) = _
  simp [Function.comp_def]

theorem leftOrder_labels (l : Fin n → Fin N) (b : Fin (m+1) → Fin N) :
    Fin.append l b ∘ (leftOrder n m).2 = Fin.append (l ∘ Fin.rev) b := by
  funext i
  cases i using Fin.addCases (m := n) (n := m+1) <;> simp [leftOrder]

theorem leftOrder_support (f : euclideanPositiveTimeSubmodule (d := 2) n)
    (g : euclideanPositiveTimeSubmodule (d := 2) (m+1))
    (x : Config 2 (n+(m+1))) (hx : x ∈ tsupport ⇑(f.val.osConjTensorProduct g.val)) :
    x ∈ osiiEuclideanOrderRegion (leftOrder n m) := by
  have hL := section43OSConjTensorProduct_tsupport_left_reflected_ordered_succRight 2 f g hx
  have hR := section43OSConjTensorProduct_tsupport_right_ordered_succRight 2 f g hx
  have hmono : StrictMono (fun i => x (section43LeftBlockReversePerm_succRight n m i) 0) := by
    intro i j hij
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j =>
        simp only [section43LeftBlockReversePerm_succRight_castAdd]
        have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
        exact neg_lt_neg_iff.mp ((hL j.rev).2 i.rev hrev)
      | right j =>
        simp only [section43LeftBlockReversePerm_succRight_castAdd,
          section43LeftBlockReversePerm_succRight_natAdd]
        exact (neg_pos.mp (hL i.rev).1).trans (hR j).1
    | right i =>
      cases j using Fin.addCases with
      | left j =>
        simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at hij
        omega
      | right j =>
        simp only [section43LeftBlockReversePerm_succRight_natAdd]
        have ht : n + i.val < n + j.val := hij
        exact (hR i).2 j (Nat.lt_of_add_lt_add_left ht)
  intro j
  change 0 < osiiEuclideanOrderAction (leftOrder n m) x j.succ 0 -
    osiiEuclideanOrderAction (leftOrder n m) x j.castSucc 0
  rw [leftOrder_action]
  exact sub_pos.mpr (hmono j.castSucc_lt_succ)

theorem OrderedRecovery.reflected (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (l : Fin n → Fin N) (b : Fin (m+1) → Fin N)
    (f : euclideanPositiveTimeSubmodule (d := 2) n)
    (g : euclideanPositiveTimeSubmodule (d := 2) (m+1))
    (hf : HasCompactSupport ⇑f.val) (hg : HasCompactSupport ⇑g.val) :
    (∫ x : Config 2 (n+(m+1)),
      (D.data (n+m) (Fin.append (m := n) (n := m+1) (l ∘ Fin.rev) b)).kernel
        (BHW.reducedDiffMap (n+(m+1)) 2
          (fun j => wickRotatePoint (x (section43LeftBlockReversePerm_succRight n m j)))) *
        f.val.osConjTensorProduct g.val x) =
      M (n+(m+1)) (Fin.append l b) (f.val.osConjTensorProduct g.val) := by
  have h := he.chamber hos (n+m) (Fin.append (m := n) (n := m+1) l b) (leftOrder n m) _
    (hasCompactSupport_osConjTensorProduct_of_hasCompactSupport 2 f.val g.val hf hg)
    (leftOrder_support f g)
  rw [leftOrder_labels] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with x
  rw [OSIIReducedForwardTubeBoundaryData.euclideanOrderKernel,leftOrder_action]
  exact congrArg (fun z => (D.data (n+m) (Fin.append (m := n) (n := m+1)
    (l ∘ Fin.rev) b)).kernel z * f.val.osConjTensorProduct g.val x)
    (wick_difference (n+m) (x ∘ section43LeftBlockReversePerm_succRight n m))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
end
