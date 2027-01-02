module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Silent
import Mathlib.Tactic.Abel

/-! Testing on a magnetic leg and killing its one-point matrix elements are linear constraints on the polarization. Their common kernel is Casimir invariant. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Test s d E} {m : Fin 2} {u v : E}
    {w w' : Space (magneticExtension (normalizedKernel Q)) Δ}

theorem Represents.zero (T : Test s d E) (m : Fin 2) : Represents T m 0 0 := by
  intro n l z hz
  rw [map_zero,inner_zero_left]

theorem Represents.add (h : Represents T m u w) (h' : Represents T m v w') :
    Represents T m (u+v) (w+w') := by
  intro n l z hz
  rw [map_add,inner_add_left,h _ hz,h' _ hz]

theorem Represents.smul (h : Represents T m u w) (c : ℝ) :
    Represents T m (c • u) (c • w) := by
  intro n l z hz
  rw [map_smul,real_inner_smul_left,h _ hz,smul_eq_mul]

theorem Represents.sub (h : Represents T m u w) (h' : Represents T m v w') :
    Represents T m (u-v) (w-w') := by
  intro n l z hz
  rw [map_sub,inner_sub_left,h _ hz,h' _ hz]

def kernel (T : Test s d E) (m : Fin 2) : Submodule ℝ E where
  carrier := {u | Represents T m u 0}
  zero_mem' := Represents.zero T m
  add_mem' := by
    intro u v hu hv n l z hz
    simpa only [add_zero] using Represents.add hu hv l hz
  smul_mem' := by
    intro c u hu n l z hz
    simpa only [smul_zero] using Represents.smul hu c l hz

def silent (T : Test s d E) (m : Fin 2) (e : ℝ) : Submodule ℝ E where
  carrier := {u | ∃ w ∈ Grade.silent G₀ Δ e, Represents T m u w.val}
  zero_mem' := ⟨0,Submodule.zero_mem _,Represents.zero T m⟩
  add_mem' := by
    rintro x y ⟨z,hz,hx⟩ ⟨w,hw,hy⟩
    exact ⟨z+w,Submodule.add_mem _ hz hw,hx.add hy⟩
  smul_mem' := by
    rintro c x ⟨z,hz,hx⟩
    exact ⟨c • z,Submodule.smul_mem _ c hz,hx.smul c⟩

variable [FiniteDimensional ℝ E]

theorem stable (hu : u ∈ silent T m e) : T.motion.angle.C u ∈ silent T m e := by
  obtain ⟨v,hv,h⟩ := hu
  let S := Grade.silent G₀ Δ e
  have hX := Grade.silent_generator (p := e) s.geometry.conformal s.geometry.bounded
    (by decide : (0:Fin 3) ≠ 1)
  have hY := Grade.silent_generator (p := e) s.geometry.conformal s.geometry.bounded
    (by decide : (0:Fin 3) ≠ 2)
  have hZ := Grade.silent_generator (p := e) s.geometry.conformal s.geometry.bounded
    (by decide : (1:Fin 3) ≠ 2)
  have h₁ := (h.deriv _ T.motion.X).deriv _ T.motion.X
  have h₂ := (h.deriv _ T.motion.Y).deriv _ T.motion.Y
  have h₃ := (h.deriv _ T.motion.Z).deriv _ T.motion.Z
  refine ⟨_,S.sub_mem (S.sub_mem (S.neg_mem (hX _ (hX _ hv))) (hY _ (hY _ hv)))
    (hZ _ (hZ _ hv)),?_⟩
  have hm := ((h₁.smul (-1)).sub h₂).sub h₃
  rw [neg_one_smul,neg_one_smul] at hm
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell
end
