module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Functional
import Mathlib.Tactic.Linarith

/-! Differentiate rotations after moving the test polarization. Only a finite-dimensional functional is differentiated on the shell side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell

open Critical QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter
open Stress (Tensor magneticExtension radialCut)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (frame_injective frame_good size_frame)
open Stress.WardFlux (radialFactor gate gate_smooth)
open Stress.WardFlux.Single (bell Captures interior_bell)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ward.Spin (frame)
open StressTensor.Unitarity (Angular)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d e : ℝ} {B : Tensor} {n : ℕ} {a b : Fin 3}
    {x y : Point 2} {z : Config 2 n}
local notation "G₀" => magneticExtension (normalizedKernel Q)
local notation "P₀" => Primary (magneticExtension (normalizedKernel Q)) Δ d
local notation "T₀" => Triple.Space (Primary (magneticExtension (normalizedKernel Q)) Δ d)
variable (s : System Q Δ)


variable {s}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Test s d E} {m : Fin 2} {u : E}
    {w : Grade.level (magneticExtension (normalizedKernel Q)) Δ e}

theorem Represents.deriv (h : Represents T m u w.val) (hij : a ≠ b)
    {J : Module.End ℝ E} (hd : Derivative T.motion.move hij J) :
    Represents T m (J u) (Grade.generator s.geometry.conformal s.geometry.bounded e hij w).val := by
  intro n l z hz
  let L := (functional T m l hz).toContinuousLinearMap
  have ht := L.hasFDerivAt.comp_hasDerivAt 0 (hd u)
  have h₁ := velocity_deriv s.geometry.conformal s.geometry.bounded
    (transverse_bound s.geometry.conformal s.geometry.bounded) hij (Grade.band _ _ _ w.property)
  have h₂ := h₁.scomp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg neg_zero.symm
  rw [neg_smul,one_smul] at h₂
  have h₃ := h₂.inner ℝ (hasDerivAt_const (0:ℝ) (state G₀ Δ l z))
  rw [inner_zero_right,zero_add] at h₃
  refine h₃.unique (ht.congr_of_eventuallyEq (.of_forall fun t => ?_))
  exact h.frame (plane_orthogonal hij (-t)) l hz

theorem Represents.spin {c : ℝ} (h : Represents T m u w.val) (he : T.motion.angle.C u = c • u) :
    (Grade.action s.geometry.conformal s.geometry.bounded e).C w = c • w := by
  apply Subtype.ext
  apply inner_vector_ext
  intro a
  let hX := (h.deriv _ T.motion.X).deriv _ T.motion.X
  let hY := (h.deriv _ T.motion.Y).deriv _ T.motion.Y
  let hZ := (h.deriv _ T.motion.Z).deriv _ T.motion.Z
  have hp := congrArg (functional T m a.label a.good) he
  rw [Angular.C,map_sub,map_sub,map_neg,map_smul,smul_eq_mul] at hp
  rw [Angular.C,Submodule.coe_sub,Submodule.coe_sub,Submodule.coe_neg,Submodule.coe_smul,
    vector_eq_state,inner_sub_left,inner_sub_left,inner_neg_left,real_inner_smul_left,h _ a.good]
  exact ((congrArg₂ (· - ·) (congrArg₂ (· - ·)
    (congrArg Neg.neg (hX _ a.good)) (hY _ a.good)) (hZ _ a.good))).trans hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell
end
