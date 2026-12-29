module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.CompactWord
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfContinuity

/-! # Reflection vectors of half-space readings

The labelled moments define a reflection space for each coordinate mirror.
Every square-integrable reading of the open half space has a vector there. The
matrix elements of the translations are the reflected pairings of the
readings in the field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open Critical.Rotation (Reflected half productTest productTest_apply moment_product)
open Critical.Reconstruction (HalfWord offsets reflect reflect_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror clusterTensor
  clusterTensor_apply coordinateFieldMirror_reflect_apply)
open Scaling.FirstZero (RegularLaw)
open Scaling.Transformation.Similarity (rigid rigid_apply)
open Recovery.Strong.Magnetic (info)
open Planar.Current.Lattice.Unique
open Stress.Shear.Net (Space)
open Stress.Shear.Net.Law (product_ae)
open Stress.Shear.Net.Window (raw)
open Stress.Multiple.Expansion.Window (Block)
open QFTInfra.WightmanAxiom (JointDistribution)
open scoped Topology InnerProductSpace

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {i : Fin 3}

/-- The open half space in one coordinate. -/
def side (i : Fin 3) : Set (Point 2) := {x | 0 < x i}

/-- A real product of tests in the half space as a labelled word. -/
def word (a : Block) (ha : Within (side i) a) : HalfWord 2 (half (coordinateFieldMirror i)) where
  order := a.n
  labels := a.l
  test := productTest a.f
  support := by
    have hc : IsClosed {x : Config 2 a.n | ∀ j, x j ∈ tsupport ⇑(a.f j)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => (isClosed_tsupport _).preimage (continuous_apply j)
    refine (closure_minimal (fun x hx => ?_) hc).trans fun x hx j => (ha j).2 (hx j)
    intro j
    refine subset_tsupport _ fun h => hx ?_
    rw [productTest_apply, Finset.prod_eq_zero (Finset.mem_univ j) h, Complex.ofReal_zero]

/-- The isometry of a motion on square-integrable functions of the field. -/
def lift (hm : RegularLaw μ) (hw : Reconstructs μ M W) (g : Move) : Space μ →ₗᵢ[ℝ] Space μ :=
  Lp.compMeasurePreservingₗᵢ ℝ g.act (Move.preserving hm hw g)

theorem raw_act (hm : RegularLaw μ) (hw : Reconstructs μ M W) (g : Move) (a : Block) :
    ⇑(lift hm hw g (raw hm.products a)) =ᵐ[μ.toMeasure] fun ω => ∏ j, g.act ω (a.tests j) :=
  (Lp.coeFn_compMeasurePreserving _ (Move.preserving hm hw g)).trans
    ((Move.preserving hm hw g).quasiMeasurePreserving.ae (product_ae hm.products a.tests))

variable (hm : RegularLaw μ) (hw : Reconstructs μ M W)

/-- The matrix element of two words is their reflected and translated moment. -/
theorem word_pair (h : Reflected M (coordinateFieldMirror i)) {a b : Block}
    (ha : Within (side i) a) (hb : Within (side i) b)
    (v : offsets (coordinateFieldMirror i).reflect (half (coordinateFieldMirror i))) :
    ⟪h.gram.vector (word a ha), h.translate v (h.gram.vector (word b hb))⟫_ℂ =
      ((⟪lift hm hw (mirror i) (raw hm.products a),
        lift hm hw (shift (-v.val)) (raw hm.products b)⟫_ℝ : ℝ) : ℂ) := by
  let f (j : Fin a.n) : RealTest :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (coordinateFieldMirror i).reflect (a.f j)
  let g (j : Fin b.n) : RealTest := SchwartzMap.compSubConstCLM ℝ v.val (b.f j)
  have ht : clusterTensor (reflect (coordinateFieldMirror i).reflect (productTest a.f))
      (productTest b.f) v.val = productTest (Fin.append f g) := by
    ext x
    rw [clusterTensor_apply, reflect_apply, productTest_apply, productTest_apply,
      productTest_apply, Fin.prod_univ_add, Complex.conj_ofReal, ← Complex.ofReal_mul]
    simp only [Fin.append_left, Fin.append_right]
    rfl
  rw [h.translate_matrix]
  change M (a.n + b.n) (Fin.append a.l b.l) (clusterTensor
    (reflect (coordinateFieldMirror i).reflect (productTest a.f)) (productTest b.f) v.val) = _
  rw [ht, moment_product hw.1, mixedMoment, L2.inner_def]
  refine congrArg Complex.ofReal (integral_congr_ae ?_)
  filter_upwards [raw_act hm hw (mirror i) a, raw_act hm hw (shift (-v.val)) b] with ω h₁ h₂
  rw [h₁, h₂, Real.inner_apply, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => congrArg ω (SchwartzMap.ext fun x => ?_)
    refine Eq.trans ?_ (rigid_apply _ _ _ (a.tests j) x).symm
    refine (congrArg₂ (fun l f => componentTest (N := 2) l f x) (Fin.append_left a.l b.l j)
      (Fin.append_left f g j)).trans ?_
    refine congrArg (fun y => componentTest (N := 2) (a.l j) (a.f j) y) (funext fun k => ?_)
    exact (coordinateFieldMirror_reflect_apply i k x).trans (mirror_point i k x).symm
  · refine Finset.prod_congr rfl fun j _ => congrArg ω (SchwartzMap.ext fun x => ?_)
    refine Eq.trans ?_ (rigid_apply _ _ _ (b.tests j) x).symm
    refine (congrArg₂ (fun l f => componentTest (N := 2) l f x) (Fin.append_right a.l b.l j)
      (Fin.append_right f g j)).trans ?_
    refine congrArg (fun y => componentTest (N := 2) (b.l j) (b.f j) y) ?_
    exact (sub_eq_add_neg x v.val).trans (shift_point (-v.val) x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
end
