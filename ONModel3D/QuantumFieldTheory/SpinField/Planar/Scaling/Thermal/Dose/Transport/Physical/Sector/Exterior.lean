module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Correspondence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Scalar

/-! Every degree of a real exterior test remains an exterior test. The
projection on degree zero is the magnetic projection by surjectivity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open Equator.Loop.Time.Light.Symmetry
open UniqueCFT.Geometry.Wedge (conjugate)
open UniqueCFT.Modular.Inclusion (StandardAt)
open Equator.Rigid.Special.Axis.MagneticNet.Charge
open scoped ComplexConjugate
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {j : E →ₗᵢ[ℂ] H}
open Thermal.Exclusion.Detection.Positive.Cross.Signed (Label Sector)
open Thermal.Exclusion.Detection.Positive

variable {Γ : Type} [AddCommGroup Γ] (A : Alphabet (stabilizer M j) Γ)
    (S : Stage M D P Ω J C l p) (g : Geometric D J C l)
    (h : Heated M D P C (unitRadial J l p) m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI
local notation "pχ" => piece h I hI
open Thermal.Exclusion.Detection.Mixing (Order PositivePlane)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open UniqueCFT.Geometry.Wedge (conjugate_commutant)
open Filter

namespace Correspondence

variable {W : Sector (fiber h I hI) Γ} (c : Correspondence A S h I hI W)
    {ι : Type*} {u : Ultrafilter ι} {R : Frame (fiber h I hI) (u : Filter ι)}
    (hr : PositivePlane R) (ho : ∀ k, Order (fiber h I hI) (W.charge k))

include c W hr ho

theorem has_part (i : Γ) (x : (F).E) : Has (A.tag i) (V ((Cross.Block.angle W hr ho).part i x)) := by
  by_cases hi : i = 0
  · subst i
    rw [c.neutral,← value_magnetic,Selection.Threshold.Fiber.mem_magnetic]
    intro χ
    obtain ⟨k,rfl⟩ := c.onto χ
    rw [← Cross.Block.charge W hr ho k]
    exact (Cross.Block.angle W hr ho).split.other _ _ k.property _
  · let k : Label Γ := ⟨i,hi⟩
    refine (c.part k _).mpr ?_
    rw [← value_project,← Cross.Block.charge W hr ho k]
    exact congrArg V ((Cross.Block.angle W hr ho).split.idem i x)

theorem exterior (a : Model M D Ω J (unitRadial J l p) m j)
    (T) (ht : T ∈ localized h I hI (M (disc 1)).commutant) (b : Γ) :
    (Cross.Block.angle W hr ho).select b T ∈ localized h I hI (M (disc 1)).commutant := by
  obtain ⟨Y,hY,hy⟩ := ht
  let L := (value_embedding h I hI).toContinuousLinearMap
  refine A.select_mem (Cross.Block.angle W hr ho) L (c.has_part A S h I hI hr ho) a.abelian a.compact a.fixed ?_ ?_ hY hy b
  · rw [VonNeumannAlgebra.commutant_commutant]
    exact a.ambient.cyclic _ Metric.isOpen_ball (Metric.nonempty_ball.mpr one_pos)
  · intro g
    rw [← conjugate_commutant,(mem_stabilizer.mp g.property).2 (disc 1) Metric.isOpen_ball]

end Correspondence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
