module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Turn
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The reflected angular reading at an integer cell centre is a translated second copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Reference Carrier Stress.Fixed
open Carrier.Spin (cellValue turn)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 Space)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

local notation "Ω" => SpinConfiguration 2
local notation "shiftSpin" => StatisticalMechanics.shift (N := 2)

/-- Centre of the reflected event, in cells. -/
def pole (h : ℕ) : Site := Pi.single (2 : Fin 3) (2*(h:ℤ))

theorem pole_norm (h : ℕ) : ‖pole h‖ = 2*(h:ℝ) := by
  rw [pole,Pi.norm_single,norm_mul,Int.norm_natCast]
  norm_num [Int.norm_eq_abs]

def flip : Group3 := (⟨1,fun i => decide (i = 2)⟩,1)

private theorem flip_site (x : Site) (i : Fin 3) :
    Recovery.Letter.Restart.Symmetry.site flip.1⁻¹ x i = if i = 2 then -x i else x i := by
  change ((flip.1⁻¹)⁻¹).pull Neg.neg x i = _
  rw [inv_inv]
  change (if decide (i = 2) then -x i else x i) = _
  simp

theorem turn_shift (z h : ℕ) (σ : Ω) :
    σ ∘ axisReflection 2 (2*((z*h:ℕ):ℤ)) = turn flip (shiftSpin (z • pole h) σ) := by
  have he : σ ∘ axisReflection 2 (2*((z*h:ℕ):ℤ)) =
      shiftSpin (z • pole h) σ ∘ Recovery.Letter.Restart.Symmetry.site flip.1⁻¹ := by
    funext x
    refine congrArg σ ?_
    funext i
    rw [Pi.add_apply,flip_site]
    by_cases hi : i = 2
    · subst i
      simp [axisReflection,pole]
      ring
    · simp [axisReflection,pole,hi]
  rw [← Spin.turn_one (σ ∘ axisReflection 2 (2*((z*h:ℕ):ℤ))),turn,turn,
    show (1:Group3).1 = (1:Space) from rfl,inv_one,map_one,he]
  rfl

local notation "moveBox" => StatisticalMechanics.move

theorem separate {x y : Site} {r s : ℕ} (h : (r:ℝ)+s < dist x y) :
    Disjoint (moveBox x (box r)) (moveBox y (box s)) := by
  refine Finset.disjoint_left.mpr fun z hx hy => ?_
  exact h.not_ge ((dist_triangle_left x y z).trans (add_le_add
    (Equator.Window.Bridge.in_cube.mp hx) (Equator.Window.Bridge.in_cube.mp hy)))

theorem pole_separate {r h : ℕ} (hr : r < h) :
    Disjoint (box r) (moveBox (pole h) (box r)) := by
  have hh : Disjoint (moveBox 0 (box r)) (moveBox (pole h) (box r)) := by
    apply separate
    rw [dist_zero_left,pole_norm]
    linarith only [(Nat.cast_lt.mpr hr : (r:ℝ) < h)]
  rwa [Wall.zero_box] at hh

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {r ℓ h : ℕ} {f : (Site → A) → ℝ}
    {P : Recovery.Letter.Sensor A 0 ℓ} {p : Letters A} {ν : ProbabilityMeasure Ω} {κ δ : ℝ}

theorem Reads.mirror (hf : Reads (box r) f) (hp : Reported ν p P κ δ) (hr : r < h)
    (hflip : ∀ σ, cellValue P f (turn flip σ) = cellValue P f σ) :
    Shell.mirror ν (cellValue P f) (width ℓ * h) =
      Real.sqrt (expect p (f * (f ∘ Reference.shift (pole h)))) := by
  rw [hf.pair (hf.shift _) (pole_separate hr) hp,Shell.mirror,hf.value_shift hp.repeated]
  refine congrArg Real.sqrt (integral_congr_ae (.of_forall fun σ => ?_))
  exact congrArg (cellValue P f σ * ·)
    ((congrArg (cellValue P f) (turn_shift (width ℓ) h σ)).trans (hflip _))

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
