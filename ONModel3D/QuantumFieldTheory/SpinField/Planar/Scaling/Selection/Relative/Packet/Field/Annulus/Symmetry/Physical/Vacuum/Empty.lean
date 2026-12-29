module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Vacuum.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Vacuum

/-! Both placements of the zero-leg word give the physical
vacuum. Its pairing with an arbitrary local reading is exactly
the expectation in the same normalized field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ p d t : ℝ} {i j : Fin 3}

open Stress.Shear (emptyWord pairing_empty)
open Stress.Shear.Positive (vacuum)
open Stress.Fusion.Odd.Layer (eventually_unit)
open Stress.Fusion.Odd.Vacuum (moment)
open Stress.Shear.Net.Window (empty empty_radial empty_raw empty_valid interior_of_valid)
variable (s : Field.Radial.System Q Δ)

include s

theorem empty_fixed : Eigen (magneticExtension (normalizedKernel Q)) Δ 0
    (vacuum (normalizedKernel Q) Δ) := by
  intro t ht
  rw [vacuum,flow_vector s.geometry.conformal s.geometry.bounded ht,orbit,scaled,
    Real.rpow_zero,one_smul,vector_eq_state,
    show t • emptyWord.point = emptyWord.point from funext fun i => Fin.elim0 i,
    show energy Δ emptyWord.length t = 1 from pow_zero _,one_smul]

theorem left (w : Word) :
    ⟪vacuum (normalizedKernel Q) Δ,vector (magneticExtension (normalizedKernel Q)) Δ w⟫ =
      moment (normalizedKernel Q) w := by
  rw [vacuum,inner_vector s.geometry.conformal]
  exact pairing_empty (fun n l x _ => congrFun (magneticExtension_spin _ n l) x) w Δ

theorem right (w : Word) :
    ⟪vector (magneticExtension (normalizedKernel Q)) Δ w,vacuum (normalizedKernel Q) Δ⟫ =
      (w.scale Δ)⁻¹ * normalizedKernel Q w.length w.label w.outer := by
  rw [vacuum,inner_vector s.geometry.conformal,pairing]
  have he : spin (magneticExtension (normalizedKernel Q)) = normalizedKernel Q :=
    funext fun m => funext (magneticExtension_spin _ m)
  rw [he]
  erw [Fin.append_right_nil w.label emptyWord.label rfl,
    Fin.append_right_nil w.outer emptyWord.point rfl]
  rfl

theorem norm_one :
    ⟪vacuum (normalizedKernel Q) Δ,vacuum (normalizedKernel Q) Δ⟫ = 1 :=
  (left s emptyWord).trans (Inversion.empty_kernel s.moments)

theorem mean {H : Field 2 → ℝ} {r : Spacing} (h : Local r H) :
    ⟪h.read s,vacuum (normalizedKernel Q) Δ⟫ =
      ∫ ω, H ω ∂(normalizedLaw Q).toMeasure := by
  have he := Field.Radial.inward_inner s 0 r (h.vector s) ⟨empty,interior_of_valid empty_valid⟩
  change ⟪(h.vector s).val,Stress.Shear.Net.Window.raw _ ((empty.invert Δ).place Δ r 0)⟫ =
    ⟪h.read s,Stress.Shear.Net.Window.radial (normalizedKernel Q) Δ empty⟫ at he
  rw [empty_raw,empty_radial s.geometry.conformal,real_inner_comm,
    Stress.Shear.Net.Law.inner_constant] at he
  exact he.symm.trans (integral_congr_ae (h.represents s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum
end
