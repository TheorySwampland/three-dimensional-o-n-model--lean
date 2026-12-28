module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Definition
import Mathlib.MeasureTheory.Group.Integral

/-! Only the even part of the change under a relative rotation is
needed. No estimate of an odd Fourier coefficient enters here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Affinity

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ}
    {W : (V → Circle) → ℝ}

def Rotates (S T : Finset V) (W : (V → Circle) → ℝ) (L : ℝ) : Prop :=
  ∀ a b : V → Circle, ∀ z : Circle, even S T W a (fun i => z * b i) ≤
    Real.exp L * even S T W a b

theorem Rotates.compare (hor : Rotates S T W L) (a : V → Circle) (z w : Circle) :
    even S T W a (fun _ => z) ≤ Real.exp L * even S T W a (fun _ => w) := by
  simpa only [div_mul_cancel] using hor a (fun _ => w) (z/w)

theorem Rotates.outside (hor : Rotates S T (graphWeight x y J) L) :
    Rotates S T (graphWeight x y (outside S x y J)) L := by
  intro a b z
  have h := hor a b z
  rw [Orthogonal.split_even,Orthogonal.split_even S T x y J,mul_left_comm] at h
  exact le_of_mul_le_mul_left h (graphWeight_pos _ _ _ _)

theorem Rotates.upper (hor : Rotates S T W L) (hc : Continuous W) (a : V → Circle) (z : Circle) :
    even S T W a (fun _ => z) ≤ Real.exp L * wiredMass S T W (fun _ => ()) a := by
  let f (b : Unit → Circle) := joint S T W a (fun _ => b ())
  let g : Unit → Circle := fun _ => -1
  have hf : Continuous f := (continuous_joint S T hc a).comp
    (continuous_pi fun _ => continuous_apply ())
  have hg : Continuous (fun b => f (g*b)) := hf.comp (continuous_const.mul continuous_id)
  have hi := hf.integrable_of_hasCompactSupport (μ := XY.product Unit) (.of_compactSpace _)
  have hj := hg.integrable_of_hasCompactSupport (μ := XY.product Unit) (.of_compactSpace _)
  have h (b) : even S T W a (fun _ => z) ≤
      Real.exp L * ((f b + f (g*b)) / 2) := by
    have he : (g*b) () = -b () := by simp [g]
    unfold f
    rw [he]
    exact hor.compare a z (b ())
  have hu := integral_mono (μ := XY.product Unit) (integrable_const _)
    (((hi.add hj).div_const 2).const_mul _) h
  simp only [Pi.add_apply,integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_div,integral_add hi hj,integral_mul_left_eq_self f g] at hu
  rw [← two_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hu
  exact hu

theorem Rotates.lower (hor : Rotates S T W L) (hc : Continuous W) (z : Circle) :
    wiredMass S T W (fun _ => ()) 1 ≤ Real.exp L * even S T W 1 (fun _ => z) := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  refine Stress.Fixed.Construction.WallGate.Tube.paired_mass hc (fun w => ?_)
  rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 2)]
  exact hor.compare 1 w z

theorem quarter_eq (S T : Finset V) (x y : E → V) (J : E → ℝ) :
    even S T (graphWeight x y J) 1 (fun _ => quarter) =
      joint S T (graphWeight x y J) 1 (fun _ => quarter) := by
  have h := Orthogonal.even_quarter S T x y J id 1
  simp only [orient_one,Finset.sum_const, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (by positivity) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin
end
