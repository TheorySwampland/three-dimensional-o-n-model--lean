module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Collar.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Collar.Mirror
public import UniqueCFT.Analysis.Modular.Conjugation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Commuting the unit disk modular action with inversion places every translated exterior test outside the larger collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost.Collar

open Real (exp log)

variable {b t K : ℝ}

open Rigid.Special.Axis.Dilation (Space Speed core unit core_mono core_translate)
open Thermal.Dose.Transport.Physical (inversion scaling clock turn disk disk_standard
  disk_dilate cones heats)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate conjugate_mul conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Modular (unitary standard automorphism)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    (S : Space G T V) (h : Speed G T)

local notation "d₁" => disk_standard h one_pos
local notation "u₁" => unitary (standard (d₁).1 (d₁).2)

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation anti)
open UniqueCFT.Geometry.Wedge (mem_conjugate)
open UniqueCFT.Modular (polar_motion conjugation_image)

theorem commute (U : Motion H) (J : Conjugation H) (B : VonNeumannAlgebra H)
    (he : ∀ x, J.act (U x) = U (J.act x)) :
    conjugate U (J.image B) = J.image (conjugate U B) := by
  apply VonNeumannAlgebra.ext
  intro X
  rw [mem_conjugate,J.mem_image,J.mem_image,mem_conjugate]
  refine iff_of_eq (congrArg (· ∈ B) (ContinuousLinearMap.ext fun x => ?_))
  change J.act (U.symm (X (U (J.act x)))) = U.symm (J.act (X (J.act (U x))))
  apply U.injective
  rw [← he,U.apply_symm_apply,U.apply_symm_apply,he]

include S

theorem inverse {r : ℝ} (hr : 0 < r) :
    (inversion h).image (disk G r) = (disk G r⁻¹).commutant := by
  apply Filtered.Collar.image (disk G) (inversion h) (scaling h)
    (conjugation_image (d₁).1 (d₁).2) (fun t => disk_dilate h S t 1) _ hr
  intro t x
  have he := (heats h S).flip t ((inversion h).act x)
  rwa [(inversion h).twice] at he

theorem outer (hK : 0 ≤ K) (ht : |t| ≤ K+2) :
    conjugate (u₁ t) (disk G 2).commutant ≤ (disk G (1+gap K)).commutant := by
  have he := inverse S h (half_pos one_pos)
  rw [show ((1:ℝ)/2)⁻¹ = 2 by norm_num] at he
  rw [← he,commute _ _ _ (polar_motion _ t)]
  refine ((inversion h).image_mono (inner S h ht)).trans ?_
  have hp : 0 < 1-gap K := by linarith only [small hK]
  rw [inverse S h hp]
  refine anti (G.net.mono (core_mono ?_))
  rw [← one_div,le_div_iff₀ hp]
  nlinarith [sq_nonneg (gap K)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost.Collar
end
