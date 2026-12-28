module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Angular
import StressTensor.IsingIII.RadialSpin.Odd.Speed

/-! On each finite radial band below energy two, a primary vector
changing sign under any coordinate half-turn vanishes. The three
turns use the same angular positivity inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open QFTInfra.Foundation QFTInfra.CFT Stress StressTensor.Unitarity
open Stress.Insertion.Radial
open Stress.Visible.Spin (Turn)
open scoped RealInnerProductSpace

namespace Rotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Angular E} {d : ℝ}

def cycle (A : Angular E) : Angular E :=
  ⟨A.Y,A.Z,A.X,A.YZ,A.ZX,A.XY,A.skewY,A.skewZ,A.skewX⟩

theorem positive (hp : A.Positive d) : (cycle A).Positive d := by
  rintro ⟨x,y,z⟩
  have hh := hp (-y,-z,x)
  rw [Angular.pair_self,Angular.pair_L] at hh ⊢
  simp only [cycle,norm_neg,inner_neg_left,map_neg,inner_neg_right,neg_neg] at hh ⊢
  have hy := A.skewY y x
  have hz := A.skewZ z x
  rw [real_inner_comm x (A.Y y)] at hy
  rw [real_inner_comm x (A.Z z)] at hz
  linarith only [hh,hy,hz]

theorem half_zero [FiniteDimensional ℝ E] (hp : A.Positive d) (hd : d < 2)
    (R : Turn A.X) (x : E) (hx : R.move Real.pi x = -x) : x = 0 := by
  by_contra h
  have hs := StressTensor.IsingIII.RadialSpin.Odd.strict_speed A hp
    (le_refl (1:ℝ)) (by linarith only [hd]) x h
  rw [one_mul] at hs
  exact hs.not_ge (R.half hx)

end Rotation

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d p : ℝ}

theorem primary_zero (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : FiniteDimensional ℝ (Band G Δ p)) (hd : d ≤ p) (hp : p < 2)
    {x : Space G Δ} (hx : x ∈ Primary G Δ d) {i j : Fin 3} (hij : i < j)
    (hs : turn G Δ i j (-Real.pi) x = -x) : x = 0 := by
  let _ : FiniteDimensional ℝ (Primary G Δ d) :=
    Submodule.finiteDimensional_of_le ((primary_le_band G Δ d).trans (band_mono hd))
  let a : Primary G Δ d := ⟨x,hx⟩
  suffices he : a = 0 from congrArg Subtype.val he
  have ha := angular_positive hc hb d
  have hd' := hd.trans_lt hp
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · exact Rotation.half_zero ha hd' (turnX hc hb d) a (Subtype.ext hs)
  · exact Rotation.half_zero (Rotation.positive ha) hd' (turnY hc hb d) a (Subtype.ext hs)
  · exact Rotation.half_zero (Rotation.positive (Rotation.positive ha)) hd' (turnZ hc hb d)
      a (Subtype.ext hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
