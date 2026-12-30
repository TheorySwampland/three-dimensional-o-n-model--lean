module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Block.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Coordinates

/-! The delayed kernel in lattice coordinates is exactly the measured
sequence of block states. Neither the change of basis nor restriction
to the centered subspace alters its coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Block

open Critical MeasureTheory Stress
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed fixed_closed fixedEigen fixedEigen_finite
  average_mem mem_eigen)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Shear.Positive (vacuum)
open Chain.Scale.Report.Gain.Carrier.Spin (vacuum_fixed)
open Chain.Scale.Report.Gain.Carrier.Recursion.Hop
open scoped RealInnerProductSpace Classical
open Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
open Chain.Scale.Report.Gain.Carrier.Recursion (inBasis inBasis_apply)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)
    {ν : Collision.State} (a : Annulus.Symmetry.Physical.Sample ν (normalizedKernel Q))
    (h : Joint Q) (hΔ : 1/2 < Δ) (hm : 8 ≤ width m)

local notation "X" => fixedEigen v.system v.orthogonal 3
local notation "Z" => vacuum (normalizedKernel Q) Δ

variable {p : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : low Q Δ p ≃L[ℝ] E) (f : low Q Δ p →L[ℝ] space Q Δ)
    (g : space Q Δ →L[ℝ] low Q Δ p)

def emit : E →L[ℝ] sector v :=
  (hop v a h hΔ hm).comp
    (((evenColumn v.system v.orthogonal Z f).codRestrict (sector v) fun x =>
      (mem_sector v).mpr ⟨evenColumn_mem v.system v.orthogonal
        (vacuum_fixed v.system v.orthogonal).2 f x,
        evenColumn_center v.system v.orthogonal (Vacuum.norm_one v.system) f x⟩).comp
      b.symm.toContinuousLinearMap)

def observe : sector v →L[ℝ] E :=
  b.toContinuousLinearMap.comp ((coefficientMap f g).comp (sector v).subtypeL)

omit [FiniteDimensional ℝ (low Q Δ p)] in
theorem emit_apply (x : E) :
    (emit v a h hΔ hm b f x).val =
      evenHop v.system h v.orthogonal hm (evenColumn v.system v.orthogonal Z f (b.symm x)) := by
  rw [emit,ContinuousLinearMap.comp_apply,hop_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_codRestrict_apply,ContinuousLinearEquiv.coe_coe]

theorem observe_apply (x : sector v) :
    observe v b f g x = b (coefficientMap f g x.val) := by
  rw [observe,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  rfl

local notation "T" => hop v a h hΔ hm
local notation "F" => emit v a h hΔ hm b f
local notation "R" => observe v b f g
local notation "U" => states v.system h v.orthogonal hm Z f g

theorem remainder_apply (x : sector v) :
    (remainder T F R x).val =
      evenHop v.system h v.orthogonal hm
        (x.val - evenColumn v.system v.orthogonal Z f (coefficientMap f g x.val)) := by
  rw [remainder,_root_.sub_apply,ContinuousLinearMap.comp_apply,Submodule.coe_sub,
    hop_apply,emit_apply,observe_apply,ContinuousLinearEquiv.symm_apply_apply,map_sub]

theorem state_eq (k : ℕ) (x : E) :
    ((remainder T F R ^ k) (F x)).val = U k (b.symm x) := by
  induction k with
  | zero =>
    rw [pow_zero,one_apply_eq_self,emit_apply,states_zero]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,remainder_apply,ih,states_succ]

theorem matrix :
    kernel T F R = inBasis b (fun k => (coefficientMap f g).comp (U k)) := by
  funext k
  refine ContinuousLinearMap.ext fun x => ?_
  rw [kernel,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    inBasis_apply,ContinuousLinearMap.comp_apply,observe_apply,state_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Block
end
