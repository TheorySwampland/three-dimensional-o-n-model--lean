module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Sites.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Extension

/-! The paired replacement has the same error bound in any larger vacuum region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset

open Matrix MeasureTheory UniqueCFT.Entropy Loop.Time.Light
open Plane (block Bit)
open Plane.Bridge (Config)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

private theorem controlled_rows_energy {X C W : Type*} [Fintype X] [Fintype C] [Fintype W]
    [DecidableEq X] [DecidableEq C] [DecidableEq W]
    (L : C → Matrix X X ℂ) (M : Matrix (X × C) W ℂ) :
    ‖Wave.rows W (controlled L) (Wave.embed M)‖ ^ 2 =
      ∑ c, ∑ w, ‖toEuclideanCLM (𝕜 := ℂ) (n := X) (L c)
        (WithLp.toLp 2 fun x => M (x,c) w)‖ ^ 2 := by
  rw [Wave.rows_embed,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type_right]
  simp only [Fintype.sum_prod_type_right,Wave.embed]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
  change (controlled L * M) (x,c) w = (L c *ᵥ (fun y => M (y,c) w)) x
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,controlled_apply,Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [ite_mul]

private theorem conjugate_rows {S D : Finset Bit} (hD : S ⊆ D)
    {X : Type*} [Fintype X] [DecidableEq X] (e : Pattern S ≃ X) (L : Matrix X X ℂ) :
    let E := (Mutual.subsetSplit hD).trans (e.prodCongr (Equiv.refl (Pattern (D \ S))))
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ E.symm).conjStarAlgEquiv
      (Wave.rows (Pattern (D \ S)) L) = Wave.onRegion hD (Matrix.reindex e.symm e.symm L) :=
  Wave.conjugate_reindex _ _

theorem vacuumAt_paired_error (ν : ProbabilityMeasure Config) {A B P Q R : Finset Sweep.Site}
    (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hR : P ∪ Q ⊆ R) (k : ℕ)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : Entry.Head A P k → I) (b : Entry.Head B Q k → J) {r : ℝ} (hr : 0 < r)
    {D : Finset Bit} (hD : block k R ⊆ D) :
    let p := siteTable ν ha hb hd R k
    ‖Wave.onRegion hD (referenceAt ν (core_subset ha hb hR) k) (vacuumAt ν D) -
      Wave.onRegion hD (pairedAt ν ha hb hd hR k a b r) (vacuumAt ν D)‖ ^ 2 ≤
      4 * (Label.leftError a p + Label.rightError b p + r * (Fintype.card I + Fintype.card J)) := by
  let p := siteTable ν ha hb hd R k
  let e := jointCoordinates ha hb hd hR k
  let d := Mutual.subsetSplit hD
  let W := Pattern (D \ block k R)
  let _ : DecidableEq W := inferInstanceAs (DecidableEq (Pattern (D \ block k R)))
  let E := d.trans (e.prodCongr (Equiv.refl W))
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ E.symm
  let μ := Plane.data ν
  let M : Matrix (SiteCore A B k × SiteRecord A B P Q R k) W ℂ :=
    .of fun x w => (Real.sqrt (UniqueCFT.Entropy.weight μ (d.symm (e.symm x,w))) : ℂ)
  let v := Wave.embed M
  let trueSlice (c : SiteRecord A B P Q R k) := sliceProject p c.1.1 c.1.2 c.2
  let pairedSlice (c : SiteRecord A B P Q R k) := pairedProject p a b r c.1.1 c.1.2 c.2
  have hv : U v = vacuumAt ν D := by
    ext w
    change (Real.sqrt (UniqueCFT.Entropy.weight μ
      (d.symm (e.symm (e (d w).1),(d w).2))) : ℂ) =
        (Real.sqrt (UniqueCFT.Entropy.weight μ w) : ℂ)
    simp only [e.symm_apply_apply,Prod.eta,d.symm_apply_apply]
  have hact (L : Matrix (SiteCore A B k × SiteRecord A B P Q R k)
      (SiteCore A B k × SiteRecord A B P Q R k) ℂ) :
      U.conjStarAlgEquiv (Wave.rows W L) = Wave.onRegion hD (Matrix.reindex e.symm e.symm L) :=
    conjugate_rows hD e L
  have hsub : controlled (fun c => trueSlice c - pairedSlice c) =
      controlled trueSlice - controlled pairedSlice := by
    ext x y
    simp only [controlled_apply,Matrix.sub_apply]
    split_ifs <;> simp
  have hrows (L T : Matrix (SiteCore A B k × SiteRecord A B P Q R k)
      (SiteCore A B k × SiteRecord A B P Q R k) ℂ) :
      Wave.rows W (L - T) v = Wave.rows W L v - Wave.rows W T v := by
    simp only [v,Wave.rows_embed,Matrix.sub_mul]
    ext w
    rfl
  let ψ (u : Entry.Rim A P k) (v : Entry.Rim B Q k) (z : SiteExterior P Q R k) (w : W) :
      EuclideanSpace ℂ (SiteCore A B k) := WithLp.toLp 2 fun x => M (x,((u,v),z)) w
  have hψ (u : Entry.Rim A P k) (v : Entry.Rim B Q k) (z : SiteExterior P Q R k)
      (x : Pattern (block k A)) (y : Pattern (block k B)) :
      (∑ w, ‖ψ u v z w (x,y)‖ ^ 2) = p ((x,u),(y,v)) z := by
    let t := e.symm ((x,y),((u,v),z))
    change (∑ w : W, ‖(Real.sqrt (UniqueCFT.Entropy.weight μ (d.symm (t,w))) : ℂ)‖ ^ 2) = _
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (weight_nonneg μ _)]
    change (∑ w : W, μ.toMeasure.real (cylinder (d.symm (t,w)))) = _
    simp_rw [show d = split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hD) from rfl,
      cylinder_split_symm]
    rw [sum_inter_cylinder μ _ (measurableSet_cylinder t)]
    exact (siteTable_weight ν ha hb hd hR k ((x,u),(y,v)) z).symm
  change ‖_‖ ^ 2 ≤ _
  rw [referenceAt_joint_project ν ha hb hd hR k,pairedAt,← hact,← hact,← hv]
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,U.symm_apply_apply,← map_sub,U.norm_map]
  change ‖Wave.rows W (controlled trueSlice) v - Wave.rows W (controlled pairedSlice) v‖ ^ 2 ≤ _
  rw [← hrows,← hsub,controlled_rows_energy]
  rw [Fintype.sum_prod_type_right]
  simp only [Fintype.sum_prod_type]
  exact pairedProject_extension_error (Label.Plane.array_nonneg (Plane.data ν) _ _ _ _)
    (Label.Plane.array_total (Plane.data ν) _ _ _ _) a b hr ψ hψ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset
end
