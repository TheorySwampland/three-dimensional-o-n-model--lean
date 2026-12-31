module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Record

/-! Read a continuous magnetic row in the radial Hilbert space. Reading the inverted row on the exterior gives the identical vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match

open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Uniqueness.Rank.Radial.Wall.Read (atom)

variable {G : Reference.Source} {X Y : Sphere.Row}
    (s : Data Q K Δ) (hg : Reference.Generates G Q)

def word (a : Block) : Sphere.Row where
  index := Fin a.n
  color := a.l
  test := a.f
  rule z := ∏ i, z i
  continuous := continuous_finsetProd _ fun _ _ => continuous_apply _

def read (hx : X.inside) (h : X.square Q) : Hall K Δ :=
  inward s 0 Sphere.unit ⟨record h,inside_unit hg hx h⟩

theorem read_norm (hx : X.inside) (h : X.square Q) :
    ‖read s hg hx h‖^2 ≤ Sphere.Row.pair Q X X :=
  (pow_le_pow_left₀ (norm_nonneg _)
    (inward_norm s 0 Sphere.unit ⟨record h,inside_unit hg hx h⟩) 2).trans_eq (record_norm h)

theorem inward_word (r : Spacing) (hX : X.compact) (P : Inner Q 0 r)
    (he : (P : Ambient Q) =ᵐ[Q.toMeasure] (X.shrink Δ r).apply) (a : Atom) :
    ⟪inward s 0 r P,radial K Δ a.val⟫ = Sphere.Row.pair Q X ((word a.val).invert Δ) := by
  rw [← inward_inner]
  have ha : (word a.val).good := a.property.1
  refine (inner_ae he (Law.product_ae s.products ((a.val.invert Δ).place Δ r 0).tests)).trans ?_
  exact (Sphere.Row.pair_move s.covariance hX (ha.invert Δ).compact r 0).symm

theorem read_word (hx : X.inside) (h : X.square Q) (a : Atom) :
    ⟪read s hg hx h,radial K Δ a.val⟫ = Sphere.Row.pair Q X ((word a.val).invert Δ) := by
  refine inward_word s _ hx.good.compact _ ?_ a
  rw [Sphere.Row.shrink_unit]
  exact record_ae h

theorem outward_read (hx : X.inside) (h : X.square Q)
    (hi : (X.invert Δ).square Q) :
    outward s 0 Sphere.unit ⟨record hi,outside s hg hx hi⟩ = read s hg hx h := by
  apply equal_of_reads s.conformal
  intro w
  let a := atom w
  have ha : (word a.val).good := a.property.1
  rw [read_word,← outward_inner]
  refine (inner_ae (record_ae hi)
    (Law.product_ae s.products (a.val.place Δ Sphere.unit 0).tests)).trans ?_
  change Sphere.Row.pair Q (X.invert Δ) ((word a.val).shrink Δ Sphere.unit) = _
  rw [Sphere.Row.shrink_unit,Sphere.Row.pair_invert s.covariance hx.good (ha.invert Δ),
    Sphere.Row.invert_invert ha]

theorem reflected_norm (hx : X.inside) (h : X.square Q) :
    Sphere.Row.pair Q X (X.invert Δ) = ‖read s hg hx h‖^2 := by
  have hi := h.invert s.covariance hx.good
  rw [← record_pair h hi,← real_inner_self_eq_norm_sq]
  have he := pairing s 0 Sphere.unit ⟨record h,inside_unit hg hx h⟩
    ⟨record hi,outside s hg hx hi⟩
  rw [outward_read s hg hx h hi] at he
  exact he

include s hg in
theorem positive : Sphere.Positive Q Δ := by
  intro I hI j f F hf hF hB
  let X : Sphere.Row := ⟨I,j,f,F,hF⟩
  obtain ⟨C,hC⟩ := hB
  have hm : MemLp X.apply 2 Q.toMeasure :=
    MemLp.of_bound X.continuous_apply.aestronglyMeasurable C
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hC _))
  have h : X.square Q := hm.integrable_sq
  exact (sq_nonneg _).trans_eq (reflected_norm s hg (X := X) hf h).symm

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
