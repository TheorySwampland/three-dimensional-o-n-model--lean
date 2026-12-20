module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.CutBound
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Suffix

/-! An arbitrary cut may reorder both blocks and have an empty side.
The word labels follow the points. Translating the whole word and
then recombining the two probes gives the specified matrix element. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Set
open scoped InnerProductSpace Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror FieldMirror unitBumpTest unitBumpTest_add
    shiftProbe shiftProbe_apply)

variable {N : ℕ+} {M : MomentFamily N} {μ : FieldLaw N} {i : Fin 3} {n k l : ℕ}

theorem split_indices (S : Set (Fin n)) :
    ∃ (k l : ℕ) (e : Fin (k+l) ≃ Fin n),
      (∀ j, e (Fin.castAdd l j) ∉ S) ∧ (∀ j, e (Fin.natAdd k j) ∈ S) := by
  let u := (Fintype.equivFin (Sᶜ : Set (Fin n))).symm
  let v := (Fintype.equivFin S).symm
  let e := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr u v).trans ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl S)))
  refine ⟨_,_,e,?_,?_⟩
  · intro j
    simpa only [e,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,Equiv.sumCongr_apply,
      Sum.map_inl,Equiv.sumComm_apply,Sum.swap_inl,Equiv.Set.sumCompl_apply_inr] using
        (Set.mem_compl_iff _ _).mp (u j).property
  · intro j
    simp [e]

theorem reindex_test (hm : RepresentsMoments μ M) (a : Fin n → Fin N)
    (f : Fin n → RealTest) (e : Fin k ≃ Fin n) :
    M k (a ∘ e) (productTest (f ∘ e)) = M n a (productTest f) := by
  rw [moment_product hm,moment_product hm]
  apply congrArg Complex.ofReal
  unfold mixedMoment
  apply integral_congr_ae
  filter_upwards with ω
  exact Equiv.prod_comp e (fun j => ω (componentTest (a j) (f j)))

theorem translate_probes (ht : Reconstruction.TranslationInvariant M) (a : Fin n → Fin N)
    (y : Config 2 n) (m : ℕ) (w : Point 2) :
    M n a (productTest (probes (fun u => y u + w) m)) =
      M n a (productTest (probes y m)) := by
  apply ht n a (-w)
  intro z
  simp only [productTest_apply,probes,unitBumpTest_add,shiftProbe_apply,sub_eq_add_neg]

def leftBlock (i : Fin 3) (e : Fin (k+l) ≃ Fin n)
    (y : Config 2 n) (m : ℕ) (w : Point 2) (j : Fin k) : RealTest :=
  (coordinateFieldMirror i).reflectTest
    (unitBumpTest (y (e (Fin.castAdd l j)) + w) (radius m) (radius_pos m))

def rightBlock (e : Fin (k+l) ≃ Fin n)
    (y : Config 2 n) (m : ℕ) (w : Point 2) (j : Fin l) : RealTest :=
  unitBumpTest (y (e (Fin.natAdd k j)) + w) (radius m) (radius_pos m)

theorem cut_moment (hm : RepresentsMoments μ M) (ht : Reconstruction.TranslationInvariant M)
    (a : Fin n → Fin N) (y : Config 2 n) (m : ℕ) (i : Fin 3)
    (S : Set (Fin n)) (e : Fin (k+l) ≃ Fin n)
    (heL : ∀ j, e (Fin.castAdd l j) ∉ S) (heR : ∀ j, e (Fin.natAdd k j) ∈ S)
    (v w u d : Point 2) (hd : u + d = v + w) :
    M (k+l) (Fin.append (fun j => a (e (Fin.castAdd l j))) (fun j => a (e (Fin.natAdd k j))))
      (productTest (mirrorTest i (leftBlock i e y m w)
        (fun j => shiftProbe d (rightBlock e y m u j)))) =
      M n a (productTest (probes (moving S v y) m)) := by
  rw [← translate_probes ht a _ m w,← reindex_test hm a _ e,
    show Fin.append (fun j => a (e (Fin.castAdd l j))) (fun j => a (e (Fin.natAdd k j))) =
      a ∘ e from Fin.append_castAdd_natAdd (m := k) (n := l) (f := a ∘ e)]
  apply congrArg (M (k+l) (a ∘ e))
  apply congrArg productTest
  funext j
  refine Fin.addCases (fun b => ?_) (fun c => ?_) j
  · apply SchwartzMap.ext
    intro z
    simp only [mirrorTest,Fin.append_left,leftBlock,Function.comp_apply,
      FieldMirror.reflectTest_apply,(coordinateFieldMirror i).reflect_involutive z,
      probes,moving,heL,ite_false,add_zero]
  · simp only [mirrorTest,Fin.append_right,rightBlock,Function.comp_apply,
      probes,moving,heR,ite_true,← unitBumpTest_add,add_assoc,hd]

theorem shifted_support (a : Fin k → Fin N) {f : Fin k → RealTest}
    (hf : tsupport ⇑(productTest f) ⊆ half (coordinateFieldMirror i) k)
    (d : Point 2) (hd : 0 ≤ d i) :
    tsupport ⇑(productTest (fun j => shiftProbe d (f j))) ⊆ half (coordinateFieldMirror i) k := by
  let u : Reconstruction.HalfWord N (half (coordinateFieldMirror i)) :=
    ⟨k,a,productTest f,hf⟩
  rw [← shift_productTest]
  exact (u.shift d (half_admissible (axis_forward i) d hd)).support

theorem cut_matrix (hm : RepresentsMoments μ M) (hr : JointMirrors M)
    (h : Reflected M (coordinateFieldMirror i))
    (a : Fin n → Fin N) (y : Config 2 n) (m : ℕ)
    (S : Set (Fin n)) (e : Fin (k+l) ≃ Fin n)
    (heL : ∀ j, e (Fin.castAdd l j) ∉ S) (heR : ∀ j, e (Fin.natAdd k j) ∈ S)
    (w : Point 2) (δ : ℝ) (j : Fin 3)
    (hf : tsupport ⇑(productTest (leftBlock i e y m (w + δ • axis i))) ⊆
      half (coordinateFieldMirror i) k)
    (hg : tsupport ⇑(productTest (rightBlock e y m (w - δ • axis i))) ⊆
      half (coordinateFieldMirror i) l)
    (t : ℝ) (ht : |t| < δ) :
    ⟪smearing h (fun b => a (e (Fin.castAdd l b))) (leftBlock i e y m (w + δ • axis i)),
      physical h (cutLine i j δ t)
        (smearing h (fun c => a (e (Fin.natAdd k c))) (rightBlock e y m (w - δ • axis i)))⟫_ℂ =
      M n a (productTest (probes (moving S (t • axis j) y) m)) := by
  let d := (2*δ) • axis i + t • axis j
  have hd : 0 ≤ d i := by
    have hδ := (abs_nonneg t).trans_lt ht
    by_cases hij : i = j
    · subst j
      simp [d,axis]
      linarith [(abs_lt.mp ht).1]
    · simp [d,axis,hij,hδ.le]
  have hgd := shifted_support (fun c => a (e (Fin.natAdd k c))) hg d hd
  rw [cutLine_real,physical_smearing h hr d hd _ hg hgd,smearing_gram h _ _ hf hgd]
  exact cut_moment hm h.invariant a y m i S e heL heR _ _ _ d (by unfold d; module)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
