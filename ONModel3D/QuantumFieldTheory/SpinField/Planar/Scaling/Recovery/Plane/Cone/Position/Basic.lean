module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Bit
import Mathlib.Tactic.FinCases

/-! Whole-plane unitary transport and the two-step rays in both orientations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Plane (Bit place block)
open Scaling.Equator.Plane.Bridge (Row Config place_zero)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Plane (Whole atom)
open scoped ComplexInnerProductSpace


variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {s : Finset Bit}

def transport (d : Sweep.Site) : Whole ν →L[ℂ] Whole ν :=
  spatial hν (place d) (place_zero d)

theorem transport_atom (d : Sweep.Site) (x : Row s) :
    transport hν d (atom ν x) = atom ν (relabel (slide d) s x) :=
  atom_slide hν d x


def offset2 (i : Fin 2) (b : Bool) (k : ℕ) : Sweep.Site :=
  Pi.single i (if b then 2*(k:ℤ) else -(2*(k:ℤ)))

theorem place_neg (d : Sweep.Site) : place (-d) = -place d := by
  funext i
  fin_cases i <;> simp [place]

theorem transport_star (d : Sweep.Site) : star (transport hν d) = transport hν (-d) := by
  rw [transport,ContinuousLinearMap.star_eq_adjoint,spatial_adjoint,transport]
  congr 1
  exact (place_neg _).symm

theorem transport_neg (d : Sweep.Site) : transport hν d * transport hν (-d) = 1 := by
  rw [transport,transport,spatial_add]
  simp only [place_neg,add_neg_cancel,spatial_zero]

theorem transport_step (d : Sweep.Site) : Commute (transport hν d) (Plane.step hν) :=
  spatial_step hν (place d) (place_zero d)

theorem transport_inner (d : Sweep.Site) (x y : Whole ν) :
    ⟪transport hν d x,y⟫ = ⟪x,transport hν (-d) y⟫ := by
  rw [← transport_star,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem transport_vacuum (d : Sweep.Site) :
    transport hν d (UniqueCFT.Entropy.Planar.vacuum face ν.toMeasure) =
      UniqueCFT.Entropy.Planar.vacuum face ν.toMeasure := by
  apply Subtype.ext
  apply Lp.ext
  have hs := Scaling.Thermal.Bond.shift_preserves hν (place d)
  have h := UniqueCFT.Entropy.Planar.vacuum_ae face ν.toMeasure
  exact ((spatial_ae hν (place d) (place_zero d) _).trans
    (hs.quasiMeasurePreserving.ae_eq_comp h)).trans h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
