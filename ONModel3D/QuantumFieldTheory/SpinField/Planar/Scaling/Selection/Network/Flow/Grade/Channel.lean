module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cubic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Changing the cutoff only changes the finite charts. The physical energy-three column and the fixed-point test are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical
open Stress (magneticExtension)
open Stress.Insertion.Radial (Eigen UnitRadius)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry
open Coordinate (chart)
open ContinuousLinearMap (adjoint)

namespace Grade.Fixed

variable {Q : FieldLaw 2} {Δ B P : ℝ} (s : Spectrum Q Δ) {κ ι : Type} [Fintype κ] [Fintype ι]
    (e : OrthonormalBasis κ ℝ (low Q Δ P))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal P))
    {r : ℕ} (b : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
local notation "K" => normalizedKernel Q
local notation "U" => fixed s.system s.orthogonal
local notation "W" => low Q Δ P
local notation "E" => fixedEigen s.system s.orthogonal 3

open Invariant (energy energy_exhaust energy_injective)

theorem slice [FiniteDimensional ℝ (low Q Δ P)] (hB : 1 < B)
    {T Y : low Q Δ P →L[ℝ] space Q Δ} (hf : Intertwines s T) (hy : Intertwines s Y) :
    Slice U (radial K Δ B) (Coordinate.synth e T) (Coordinate.read e (adjoint Y))
      (fold s e u) (spread s e u) := by
  refine ⟨retract s e u,?_,writes s e u hf,fun x => expand s e u (reads s hy x)⟩
  intro x j
  have ht : UnitRadius B⁻¹ := ⟨inv_pos.mpr (one_pos.trans hB),inv_le_one_of_one_le₀ hB.le⟩
  unfold radial
  rw [action_flow s.system s.orthogonal ht,x.property j]

variable {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}

theorem channel (hB : 1 < B)
    (h : Slice U (radial K Δ B) f g (fold s e u) (spread s e u))
    (c : Control (radial K Δ B) f g D (B^3)) :
    Channel (B^3 • h.step) h.inner h.outer (h.dual D) (energy s b) (1/2) := by
  have hp := pow_pos (one_pos.trans hB) 3
  have he (x : U) : B^3 • h.step x = x ↔ Eigen (magneticExtension K) Δ 3 x.val := by
    rw [Subtype.ext_iff]
    change B^3 • radial K Δ B x.val = x.val ↔ _
    have hh := radial_fixed_iff (x := x.val) s.system hB (show (3:ℝ) < 44 by norm_num)
    rw [Real.rpow_ofNat] at hh
    exact hh
  refine (h.control c hp.le).channel hp.le le_rfl ?_
    (fun x hx => energy_exhaust s b x ((he x).mp hx)) (energy_injective s b)
  intro y
  exact (he _).mpr (mem_eigen.mp ((chart b).symm y).property.1)

end Grade.Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
