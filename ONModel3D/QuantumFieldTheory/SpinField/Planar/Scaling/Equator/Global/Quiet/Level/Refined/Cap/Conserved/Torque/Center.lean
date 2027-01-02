module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Pulse.Place
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Move either member of a separated antipodal pair to the center without changing scale. The two resulting exterior words differ by full inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Torque

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Visible.Spin (Family)
open Stress.WardFlux (radialFactor)
open Stress.WardFlux.Single (localCharge Captures bell interior_bell)
open Flux (exterior)
open Pulse (Place label)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Flow (Spectrum)
open Equator.Rigid (normalizedKernel)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ}
    {m : Fin 2} {z : Config 2 1} {y : Config 2 2} {R : Tensor} {i : Fin 2}
    {V : Family (Space G Δ)} {w : Space G Δ}
local notation "G₀" => magneticExtension (normalizedKernel Q)


def reverse (z : Config 2 1) := (-1:Tensor).mulVec ∘ z

theorem rev_good (hz : Good z) : Good (reverse z) := hz.spatial (by simp)

def pair (z : Config 2 1) : Config 2 2 :=
  ![-((1/2:ℝ) • inversion (z 0)),(1/2:ℝ) • inversion (z 0)]

theorem shift_zero (z : Config 2 1) : pair z 1 - pair z 0 = inversion (z 0) := by
  change (1/2:ℝ) • inversion (z 0) - -((1/2:ℝ) • inversion (z 0)) = _
  module

theorem distinct (hz : Good z) : Function.Injective (pair z) := by
  refine Matrix.injective_pair_iff_ne.mpr ?_
  change pair z 0 ≠ pair z 1
  exact Ne.symm (sub_ne_zero.mp (by rw [shift_zero]; exact inv_ne (hz.2.1 0)))

theorem away (hz : Good z) : ∀ i, pair z i ≠ 0 := by
  have he := smul_ne_zero (by norm_num : (1/2:ℝ) ≠ 0) (inv_ne (hz.2.1 0))
  intro i
  fin_cases i
  · exact neg_ne_zero.mpr he
  exact he

def left (hz : Good z) : Place (n := 1) (pair z) 0 where
  scale := 1
  point := z
  pos := one_pos
  good := hz
  moved := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Flux.move,exterior]
    | succ i =>
      fin_cases i
      simpa [Flux.move,exterior] using shift_zero z

def right (hz : Good z) : Place (n := 1) (pair z) 1 where
  scale := 1
  point := reverse z
  pos := one_pos
  good := rev_good hz
  moved := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Flux.move,exterior]
    | succ i =>
      fin_cases i
      have h : inversion (reverse z 0) = -inversion (z 0) := by
        rw [reverse,Function.comp_apply,inv_spatial (by simp : (-1:Tensor).transpose * (-1) = 1),
          Matrix.neg_mulVec,Matrix.one_mulVec]
      change (_ : Point 2) = inversion (reverse z 0)
      rw [h,← shift_zero z,neg_sub]
      change (1:ℝ) • (pair z ((Equiv.swap (0:Fin 2) 1) 1) - pair z 1) = _
      rw [Equiv.swap_apply_right,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Torque
end
