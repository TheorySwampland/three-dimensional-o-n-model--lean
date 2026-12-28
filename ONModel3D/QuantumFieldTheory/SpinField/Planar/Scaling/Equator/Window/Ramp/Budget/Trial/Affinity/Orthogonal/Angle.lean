module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Sign
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-! Pair a constant pin with its negative. Haar averaging recovers
a free common angle, and a sum over the transverse signs makes the
two perpendicular pins identical. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored Stress.Fixed.Construction.WallGate

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ} {δ : ℝ} {q : V → V}

variable {W : (V → Circle) → ℝ}

theorem rotate (hor : Orbit S T W δ) (a : V → Circle) (z w : Circle) :
    even S T W a (fun _ => z) ≤ Real.exp (δ^2) * even S T W a (fun _ => w) := by
  simpa only [div_mul_cancel] using hor.rotate a (fun _ => w) (z/w)

theorem even_wired (hor : Orbit S T W δ) (hc : Continuous W) (a : V → Circle) (z : Circle) :
    even S T W a (fun _ => z) ≤ Real.exp (δ^2) * wiredMass S T W (fun _ => ()) a := by
  let f (b : Unit → Circle) := joint S T W a (fun _ => b ())
  let g : Unit → Circle := fun _ => -1
  have hf : Continuous f := (continuous_joint S T hc a).comp
    (continuous_pi fun _ => continuous_apply ())
  have hg : Continuous (fun b => f (g*b)) := hf.comp (continuous_const.mul continuous_id)
  have hi := hf.integrable_of_hasCompactSupport (μ := XY.product Unit) (.of_compactSpace _)
  have hj := hg.integrable_of_hasCompactSupport (μ := XY.product Unit) (.of_compactSpace _)
  have h (b) : even S T W a (fun _ => z) ≤
      Real.exp (δ^2) * ((f b + f (g*b)) / 2) := by
    have he : (g*b) () = -b () := by simp [g]
    unfold f
    rw [he]
    exact rotate hor a z (b ())
  have hu := integral_mono (μ := XY.product Unit) (integrable_const _)
    (((hi.add hj).div_const 2).const_mul _) h
  simp only [Pi.add_apply,integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_div,integral_add hi hj,integral_mul_left_eq_self f g] at hu
  rw [← two_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hu
  exact hu

theorem invert (S T : Finset V) (x y : E → V) (J : E → ℝ) (a b : V → Circle) :
    joint S T (graphWeight x y J) a⁻¹ b⁻¹ = joint S T (graphWeight x y J) a b := by
  have he (U : Finset V) (c d : V → Circle) :
      fixAngles U c⁻¹ d⁻¹ = (fixAngles U c d)⁻¹ := by
    funext i
    by_cases hi : i ∈ U <;> simp [fixAngles,hi]
  unfold joint pinned
  rw [he,← integral_inv_eq_self (fun z =>
    graphWeight x y J (fixAngles (S ∪ T) (fixAngles S a b)⁻¹ z)) (XY.product V)]
  exact integral_congr_ae (ae_of_all _ fun z => by
    simp only [he,Stress.Fixed.Construction.Displacement.Even.graph_inv])

theorem even_quarter (S T : Finset V) (x y : E → V) (J : E → ℝ) (q : V → V)
    (a : V → Circle) :
    let W := graphWeight x y J
    (∑ r, even S T W (orient q a r) (fun _ => quarter)) =
      ∑ r, joint S T W (orient q a r) (fun _ => quarter) := by
  intro W
  let f (r : V → Bool) := fun i => !(r i)
  have hf : Function.Involutive f := fun r => funext fun i => Bool.not_not (r i)
  have hq : (fun _ : V => -quarter) = (fun _ => quarter)⁻¹ := by
    funext _
    apply Circle.ext
    simp [coe_quarter]
  have he (r : V → Bool) : orient q a (f r) = (orient q a r)⁻¹ := by
    funext i
    cases h : r (q i) <;> simp [f,orient,reflect,h]
  have hi : (∑ r, joint S T W (orient q a r) (fun _ => -quarter)) =
      ∑ r, joint S T W (orient q a r) (fun _ => quarter) := by
    rw [← Fintype.sum_bijective f hf.bijective _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [he,hq]
    exact invert _ _ _ _ _ _ _
  unfold even
  rw [← Finset.sum_div,Finset.sum_add_distrib,hi,← two_mul,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal
