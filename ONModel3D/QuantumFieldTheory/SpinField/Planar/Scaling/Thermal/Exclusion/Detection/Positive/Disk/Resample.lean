module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Exterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Gram

/-! Resampling a real product kernel gives the Haar scalar product
of its two output tests. The exterior multipliers survive unchanged.
The two input tests form a single insertion on the original graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

open Positive.Opposite (turn reverse)
open Wall (predict)

theorem exterior_fill (U : Exterior h) (σ : SpinConfiguration 2) (x : Config (Patch h)) :
    U.val (fillRegion (square h) σ x) = U.val σ := by
  refine U.property fun y hy => ?_
  change fillRegion (square h) σ x y = _
  rw [fillRegion,dite_eq_right (show y ∉ square h from hy.2)]

theorem element_fill (f g : Test (Patch h)) (σ : SpinConfiguration 2) (x : Config (Patch h)) :
    element f g (fillRegion (square h) σ x) =
      g x * ⟪lift f,lift (Square.column h σ)⟫_ℝ / Square.column h σ x := by
  have hc : coord h (fillRegion (square h) σ x) = x := by
    funext i
    change fillRegion (square h) σ x i.val = _
    rw [fillRegion,dite_eq_left i.property]
  have he : Square.column h (fillRegion (square h) σ x) = Square.column h σ := by
    ext y
    change amplitude (cube h) (energy h)
      (overwrite (embed h) (project h (fillRegion (square h) σ x)) y) = _
    rw [project_fill,write_write]
    rfl
  have hb : bottom h (fillRegion (square h) σ x) = Square.column h σ x := by
    change amplitude (cube h) (energy h) (project h (fillRegion (square h) σ x)) = _
    rw [project_fill]
    rfl
  simp only [element,ContinuousMap.coe_mk,hc,he,hb]

set_option maxHeartbeats 400000 in
theorem resample (hh : 1 ≤ h) (U V : Exterior h) (f g p q : Test (Patch h)) :
    predict (square h) ((U.val * element f g) * reverse (V.val * element p q)) =
      ⟪lift g,lift q⟫_ℝ • predict (square h) ((U.val * V.val) * element f p) := by
  refine ContinuousMap.ext fun σ => ?_
  obtain ⟨c,hc⟩ := Gram.density hh σ
  let A := Square.column h σ
  let B := Square.column h (turn σ)
  let d := U.val σ * V.val σ * c * ⟪lift f,lift A⟫_ℝ
  let T := (U.val * element f g) * reverse (V.val * element p q)
  let S := (U.val * V.val) * element f p
  have h₁ (x : Config (Patch h)) :
      T (fillRegion (square h) σ x) * Square.density h σ x =
        (d * ⟪lift p,lift B⟫_ℝ) * (g x * q x) := by
    let τ := fillRegion (square h) σ x
    change (U.val τ * element f g τ * (V.val (turn τ) * element p q (turn τ))) *
      Square.density h σ x = _
    rw [fixed_on V]
    dsimp only [τ,d,A,B]
    rw [exterior_fill,exterior_fill,Opposite.turn_fill,element_fill,element_fill,hc]
    have hp := Square.column_pos h σ x
    have hq := Square.column_pos h (turn σ) x
    field_simp
  have h₂ (x : Config (Patch h)) :
      S (fillRegion (square h) σ x) * Square.density h σ x = d * (p x * B x) := by
    dsimp only [S,d,A,B,ContinuousMap.mul_apply]
    rw [exterior_fill,exterior_fill,element_fill,hc]
    have hp := Square.column_pos h σ x
    field_simp
  change (∫ x, T (fillRegion (square h) σ x) * Square.density h σ x ∂prior (Patch h)) /
    Square.mass h σ = ⟪lift g,lift q⟫_ℝ * ((∫ x, S (fillRegion (square h) σ x) *
      Square.density h σ x ∂prior (Patch h)) / Square.mass h σ)
  simp_rw [h₁,h₂,integral_const_mul,inner_lift]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
