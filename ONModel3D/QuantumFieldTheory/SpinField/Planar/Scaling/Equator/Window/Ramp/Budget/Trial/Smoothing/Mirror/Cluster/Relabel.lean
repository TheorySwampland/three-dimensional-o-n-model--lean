module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster.Weight

/-! # Coordinate signs on a positive-likelihood record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open LayerBridge.Twist (graphWeight)
open WallGate
open Classical

variable {A U B Ω : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site}

open Critical.AxialComparison (adjustSign adjustSign_apply)
open Uncolored (coord)
open XY.Current (internalBonds)
variable (o : ↥Ω) {a : ↥Ω → Circle}

theorem consistent (ha : A ⊆ Ω) (U : Finset Site) (hk : inner o ω a ≠ 0)
    (i : Fin 2) (j : ↥Ω) :
    adjustSign (coord i (a j)) = adjustSign (coord i (a (q o U ω i j))) := by
  have h : sample Ω (kernel ω) a ≠ 0 := left_ne_zero_of_mul hk
  have he (e : ↥(internalBonds A)) (hω : ω i e = true) :
      coord i (a (WallGate.index o e.val.1)) < 0 ↔
        coord i (a (WallGate.index o (target e.val))) < 0 := by
    rcases mul_pos_iff.mp (Uncolored.open_positive o ha h i e hω) with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact iff_of_false (not_lt.mpr hl.le) (not_lt.mpr hr.le)
    exact iff_of_true hl hr
  have hs := Band.preserve (P := fun z => coord i (a (WallGate.index o z)) < 0) he
    (root_link U ω i j.val)
  rw [show WallGate.index o j.val = j from Subtype.ext (Uncolored.index_val o j.property)] at hs
  simp only [adjustSign,hs]
  rfl

def relabel (a : ↥Ω → Circle) (i : Fin 2) : Equiv.Perm (↥Ω → Bool) :=
  Equiv.piCongrRight fun j => adjustSign (coord i (a j))

theorem rotate_eq_flip (ha : A ⊆ Ω) (U : Finset Site) (hk : inner o ω a ≠ 0)
    (u v : ↥Ω → Bool) :
    rotate o U ω a u v =
      flip (q o U ω 0) (q o U ω 1) (relabel a 0 u) (relabel a 1 v) a := by
  funext j
  apply Circle.ext
  apply Complex.ext
  · change XY.re (rotate o U ω a u v j) = XY.re _
    rw [rotate,Pin.angle_re,flip,turn_re,adjustSign_apply]
    have hh := consistent o ha U hk 0 j
    rw [Uncolored.coord_zero] at hh
    rw [hh]
    rfl
  change XY.im (rotate o U ω a u v j) = XY.im _
  rw [rotate,Pin.angle_im,flip,turn_im,adjustSign_apply]
  have hh := consistent o ha U hk 1 j
  rw [Uncolored.coord_one] at hh
  rw [hh]
  rfl

theorem inner_rotate (ha : A ⊆ Ω) (U : Finset Site) (hk : inner o ω a ≠ 0)
    (u v : ↥Ω → Bool) : inner o ω (rotate o U ω a u v) = inner o ω a := by
  rw [rotate_eq_flip o ha U hk,inner_flip o ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster
end
