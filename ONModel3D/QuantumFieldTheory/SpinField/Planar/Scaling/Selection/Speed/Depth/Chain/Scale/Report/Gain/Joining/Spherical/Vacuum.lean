module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Vacuum

/-! The field constant gives the same vacuum at every radius.
Pairing with it takes the expectation on either side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Net.Window (Atom reflected placed radial)
open Stress.Insertion.Radial (BoundedOrbit)
open Current.Lattice.Unique (regionSpace)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}


open Stress.Shear.Positive (vacuum)
open Stress.Shear.Net.Window (empty empty_raw empty_radial empty_valid interior_of_valid)

variable (s : Data Q K Δ) (r : Spacing)

theorem outward_inner (Y : Outer s 0 r) (b : Atom) :
    ⟪(Y : Ambient Q),placed s.products Δ 0 r b⟫ =
      ⟪outward s 0 r Y,radial K Δ b.val⟫ :=
  Stress.Shear.Net.Packet.test (V := fun a : Atom => radial K Δ a.val)
    rfl (fun a b => (Window.reflected_isometry s.products s.covariance 0 r a b).symm)
    (cross_reverse s 0 r) Y (fun a => (cross_reverse s 0 r a b).symm)

theorem empty_placed (hm : Collision.HasProducts Q) (Δ : ℝ) :
    placed hm Δ 0 r ⟨empty,interior_of_valid empty_valid⟩ = Law.constant Q := by
  apply Lp.ext
  filter_upwards [Law.product_ae hm (empty.place Δ r 0).tests,
    Law.constant_ae Q] with ω hp he
  refine hp.trans (Eq.trans ?_ he.symm)
  exact Fintype.prod_empty (ι := Fin 0) _

theorem constant_image (P : Inner Q 0 r) (hP : (P : Ambient Q) = Law.constant Q) :
    inward s 0 r P = vacuum K Δ :=
  (inward_single s 0 r P ⟨empty,interior_of_valid empty_valid⟩
    (hP.trans (empty_placed r s.products Δ).symm)).trans (empty_radial s.conformal)

theorem inner_mean (P : Inner Q 0 r) :
    ⟪inward s 0 r P,vacuum K Δ⟫ = ∫ ω, (P : Ambient Q) ω ∂Q.toMeasure := by
  have he := inward_inner s 0 r P ⟨empty,interior_of_valid empty_valid⟩
  change ⟪(P : Ambient Q),Window.raw _ ((empty.invert Δ).place Δ r 0)⟫ =
    ⟪_,radial K Δ empty⟫ at he
  rw [empty_raw,empty_radial s.conformal,real_inner_comm,Law.inner_constant] at he
  exact he.symm

theorem outer_mean (Y : Outer s 0 r) :
    ⟪outward s 0 r Y,vacuum K Δ⟫ = ∫ ω, (Y : Ambient Q) ω ∂Q.toMeasure := by
  have he := outward_inner s r Y ⟨empty,interior_of_valid empty_valid⟩
  rw [empty_placed,real_inner_comm,Law.inner_constant] at he
  exact (congrArg (fun w => ⟪outward s 0 r Y,w⟫) (empty_radial s.conformal).symm).trans he.symm

include s in
theorem vacuum_unit : ‖vacuum K Δ‖ = 1 := by
  let r : Spacing := ⟨1,one_pos⟩
  let P : Inner Q 0 r := ⟨_,Law.constant_mem Q 0 _⟩
  have he := inner_mean s r P
  rw [constant_image s r P rfl,real_inner_self_eq_norm_sq] at he
  have h : ‖vacuum K Δ‖^2 = 1 := he.trans (by
    change (∫ ω, Law.constant Q ω ∂Q.toMeasure) = 1
    rw [integral_congr_ae (Law.constant_ae Q)]
    simp)
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_one] using congrArg Real.sqrt h

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
