module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Sites.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Coordinate

/-! The two conditional operators on the actual finite spin region.
The paired operator uses only the two local references and one diagonal reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset

open Matrix MeasureTheory UniqueCFT.Entropy Loop.Time.Light
open Plane (block Bit)
open Plane.Bridge (Config)
open scoped Kronecker Matrix.Norms.L2Operator

local notation "Pattern" => UniqueCFT.Entropy.Pattern

def siteExpand {S D : Finset Bit} (h : S ⊆ D) (M : Matrix (Pattern S) (Pattern S) ℂ) :
    Matrix (Pattern D) (Pattern D) ℂ :=
  (toEuclideanCLM (𝕜 := ℂ) (n := Pattern D)).symm (Wave.onRegion h M)

private theorem siteExpand_product {S T D : Finset Bit}
    (hd : Disjoint S T) (hD : S ∪ T ⊆ D)
    (X : Matrix (Pattern S) (Pattern S) ℂ) (Y : Matrix (Pattern T) (Pattern T) ℂ) :
    siteExpand (Finset.subset_union_left.trans hD) X *
        siteExpand (Finset.subset_union_right.trans hD) Y =
      Matrix.reindex (Wave.pattern hd hD).symm (Wave.pattern hd hD).symm
        ((X ⊗ₖ Y) ⊗ₖ (1 : Matrix (Pattern (D \ (S ∪ T))) (Pattern (D \ (S ∪ T))) ℂ)) := by
  apply (toEuclideanCLM (𝕜 := ℂ) (n := Pattern D)).injective
  calc
    _ = Wave.onRegion (Finset.subset_union_left.trans hD) X *
        Wave.onRegion (Finset.subset_union_right.trans hD) Y := by
      rw [map_mul]
      exact congrArg₂ (· * ·) (StarAlgEquiv.apply_symm_apply _ _) (StarAlgEquiv.apply_symm_apply _ _)
    _ = _ := ?_
  rw [← Wave.permute_west hd hD,← Wave.permute_east hd hD,← map_mul]
  simp only [Wave.west,Wave.east,Wave.rows,← map_mul,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  exact Wave.conjugate_reindex (Wave.pattern hd hD) _

variable (ν : ProbabilityMeasure Config) {A B P Q R : Finset Sweep.Site}
    (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hR : P ∪ Q ⊆ R) (k : ℕ)
    {I J : Type} [DecidableEq I] [DecidableEq J] (a : Entry.Head A P k → I) (b : Entry.Head B Q k → J)
    (r : ℝ)

def siteScale (w : Pattern (block k R)) : ℂ :=
  let c := jointCoordinates ha hb hd hR k w
  (pairedScale (siteTable ν ha hb hd R k) a b r c.2.1.1 c.2.1.2 c.2.2 c.1 : ℂ)

def pairedAt : Matrix (Pattern (block k R)) (Pattern (block k R)) ℂ :=
  let e := jointCoordinates ha hb hd hR k
  Matrix.reindex e.symm e.symm (controlled fun c =>
    pairedProject (siteTable ν ha hb hd R k) a b r c.1.1 c.1.2 c.2)

theorem pairedAt_star : star (pairedAt ν ha hb hd hR k a b r) = pairedAt ν ha hb hd hR k a b r := by
  unfold pairedAt
  change (Matrix.reindex _ _ _).conjTranspose = _
  rw [conjTranspose_reindex]
  congr 1
  change star (controlled _) = _
  rw [← controlled_star]
  simp only [pairedProject_star]

theorem pairedAt_norm [Fintype I] [Fintype J] (hr : 0 < r) :
    ‖pairedAt ν ha hb hd hR k a b r‖ ≤ 1 := by
  unfold pairedAt
  rw [norm_reindex]
  exact controlled_norm_le _ zero_le_one fun c =>
    pairedProject_norm (Label.Plane.array_nonneg (Plane.data ν) _ _ _ _)
      a b hr c.1.1 c.1.2 c.2

omit [DecidableEq I] [DecidableEq J] in
private theorem expanded_references :
    siteExpand (Plane.block_mono (le_refl k) (Finset.subset_union_left.trans hR))
        (referenceAt ν ha k) *
      siteExpand (Plane.block_mono (le_refl k) (Finset.subset_union_right.trans hR))
        (referenceAt ν hb k) =
    let e := jointCoordinates ha hb hd hR k
    let p := siteTable ν ha hb hd R k
    Matrix.reindex e.symm e.symm (controlled fun c : SiteRecord A B P Q R k =>
      (Clamp.reference (conditional (Label.left p) c.1.1)).map Complex.ofReal ⊗ₖ
      (Clamp.reference (conditional (Label.right p) c.1.2)).map Complex.ofReal) := by
  rw [siteExpand_product (Plane.block_disjoint k hd) (block_union_subset hR k)]
  let e := jointCoordinates ha hb hd hR k
  let f := Wave.pattern (Plane.block_disjoint k hd) (block_union_subset hR k)
  let p := siteTable ν ha hb hd R k
  have he (x : SiteCore A B k) (c : SiteRecord A B P Q R k) :
      f (e.symm (x,c)) =
        (((Mutual.subsetSplit (Plane.block_mono (le_refl k) ha)).symm (x.1,c.1.1),
          (Mutual.subsetSplit (Plane.block_mono (le_refl k) hb)).symm (x.2,c.1.2)),c.2) := by
    change f (f.symm _) = _
    exact f.apply_symm_apply _
  ext w w'
  obtain ⟨⟨x,⟨⟨u,v⟩,z⟩⟩,rfl⟩ := e.symm.surjective w
  obtain ⟨⟨x',⟨⟨u',v'⟩,z'⟩⟩,rfl⟩ := e.symm.surjective w'
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm]
  change (((referenceAt ν ha k ⊗ₖ referenceAt ν hb k) ⊗ₖ
    (1 : Matrix (SiteExterior P Q R k) (SiteExterior P Q R k) ℂ))
      (f (e.symm (x,((u,v),z)))) (f (e.symm (x',((u',v'),z'))))) =
    (controlled (fun c : SiteRecord A B P Q R k =>
      (Clamp.reference (conditional (Label.left p) c.1.1)).map Complex.ofReal ⊗ₖ
      (Clamp.reference (conditional (Label.right p) c.1.2)).map Complex.ofReal))
      (e (e.symm (x,((u,v),z)))) (e (e.symm (x',((u',v'),z'))))
  rw [he,he,e.apply_symm_apply,e.apply_symm_apply]
  simp only [Matrix.kronecker_apply,referenceAt,controlledReference,Matrix.reindex_apply,
    Matrix.submatrix_apply,Equiv.symm_symm,Equiv.apply_symm_apply,controlled_apply,
    Matrix.one_apply,Prod.mk.injEq]
  have hL : conditional (Label.left p) u = Clamp.kernel ν.toMeasure (Entry.head A P k) u :=
    funext (conditional_site_left ν ha hb hd R k u)
  have hR' : conditional (Label.right p) v = Clamp.kernel ν.toMeasure (Entry.head B Q k) v :=
    funext (conditional_site_right ν ha hb hd R k v)
  rw [hL,hR']
  by_cases hu : u = u' <;> by_cases hv : v = v' <;> by_cases hz : z = z' <;>
    simp only [hu,hv,hz,ite_true,ite_false,true_and,false_and,and_false,mul_zero,zero_mul,mul_one]
  rfl

theorem pairedAt_factor :
    pairedAt ν ha hb hd hR k a b r =
      diagonal (siteScale ν ha hb hd hR k a b r) *
        (siteExpand (Plane.block_mono (le_refl k) (Finset.subset_union_left.trans hR))
          (referenceAt ν ha k) *
         siteExpand (Plane.block_mono (le_refl k) (Finset.subset_union_right.trans hR))
          (referenceAt ν hb k)) *
        diagonal (siteScale ν ha hb hd hR k a b r) := by
  let e := jointCoordinates ha hb hd hR k
  let p := siteTable ν ha hb hd R k
  let F := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  let L (w : SiteCore A B k × SiteRecord A B P Q R k) : ℂ :=
    (pairedScale p a b r w.2.1.1 w.2.1.2 w.2.2 w.1 : ℂ)
  have hL : F (diagonal L) = diagonal (siteScale ν ha hb hd hR k a b r) :=
    submatrix_diagonal_equiv L e
  let ref (c : SiteRecord A B P Q R k) :=
    (Clamp.reference (conditional (Label.left p) c.1.1)).map Complex.ofReal ⊗ₖ
    (Clamp.reference (conditional (Label.right p) c.1.2)).map Complex.ofReal
  have hC : controlled (fun c : SiteRecord A B P Q R k =>
      pairedProject p a b r c.1.1 c.1.2 c.2) = diagonal L * controlled ref * diagonal L := by
    simp_rw [pairedProject_factor]
    simp only [controlled_mul,controlled_diagonal]
    rfl
  rw [expanded_references ν ha hb hd hR k]
  change F (controlled _) = diagonal _ * F (controlled ref) * diagonal _
  rw [hC,map_mul,map_mul,hL]

omit [DecidableEq I] [DecidableEq J] in
theorem referenceAt_joint_project :
    referenceAt ν (core_subset ha hb hR) k =
      let e := jointCoordinates ha hb hd hR k
      Matrix.reindex e.symm e.symm (controlled fun c : SiteRecord A B P Q R k =>
        sliceProject (siteTable ν ha hb hd R k) c.1.1 c.1.2 c.2) := by
  let e := jointCoordinates ha hb hd hR k
  let f := coreCoordinates ha hb hd k
  let g := recordCoordinates ha hb hd hR k
  let s := Mutual.subsetSplit (Plane.block_mono (le_refl k) (core_subset ha hb hR))
  have he (x : SiteCore A B k) (c : SiteRecord A B P Q R k) :
      s (e.symm (x,c)) = (f.symm x,g.symm c) := by
    rw [show e = s.trans (f.prodCongr g) from jointCoordinates_split ha hb hd hR k]
    simp only [Equiv.symm_trans_apply,Equiv.apply_symm_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map]
  ext w w'
  obtain ⟨⟨x,c⟩,rfl⟩ := e.symm.surjective w
  obtain ⟨⟨y,d⟩,rfl⟩ := e.symm.surjective w'
  simp only [referenceAt,controlledReference,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm]
  change controlled _ (s (e.symm (x,c))) (s (e.symm (y,d))) =
    controlled _ (e (e.symm (x,c))) (e (e.symm (y,d)))
  rw [he,he,e.apply_symm_apply,e.apply_symm_apply]
  simp only [controlled_apply,g.symm.injective.eq_iff]
  by_cases h : c = d
  · subst d
    simp only [ite_true]
    simp only [Clamp.reference,Matrix.map_apply,Matrix.of_apply,Complex.ofReal_mul,
      show f = coreCoordinates ha hb hd k from rfl,show g = recordCoordinates ha hb hd hR k from rfl,
      kernel_site_joint ν ha hb hd hR k,sliceProject,realOuter,sliceAmplitude]
  · simp only [ite_eq_right h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset
end
