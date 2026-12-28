module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Word

/-!
# Magnetic endpoint pairing as a radial scalar product

The change of scale leaves one fixed positive weight per inverted
word. The inner word carries its own normalization at each radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r t : ℝ}

/-- Move both configurations by a common dilation. -/
theorem point_dilate (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (hr : 0 < r) (ht : UnitRadius t) (x y : Word) :
    ⟪vector G Δ x, flow G Δ t (vector G Δ y)⟫_ℝ =
      (x.scale Δ)⁻¹ * energy Δ x.length r *
        (energy Δ y.length (r*t) *
          spin G (x.length+y.length) (Fin.append x.label y.label)
            (Fin.append (r • x.outer) ((r*t) • y.point))) := by
  let z := Fin.append x.outer (t • y.point)
  have hi : Function.Injective z := x.joint_distinct (ht.word y)
  have hd := dilate_spin hc (Fin.append x.label y.label) hi 0 hr
  have hp : (fun i => r • (1 : Tensor).mulVec (z i) + 0) =
      Fin.append (r • x.outer) ((r*t) • y.point) := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [z]
    | right i => simp [z,smul_smul]
  have ha : r ^ (-((x.length+y.length:ℕ):ℝ) * Δ) =
      (energy Δ x.length r * energy Δ y.length r)⁻¹ := by
    rw [neg_mul,Real.rpow_neg hr.le,← energy_eq Δ _ hr,energy,energy,energy,pow_add]
  rw [hp,ha] at hd
  have he : orbit G Δ t y = energy Δ y.length t • vector G Δ (ht.word y) := by
    rw [vector_eq_state]
    rfl
  have hs : ⟪vector G Δ x, vector G Δ (ht.word y)⟫_ℝ =
      (x.scale Δ)⁻¹ * spin G _ (Fin.append x.label y.label) z :=
    inner_vector hc x (ht.word y)
  rw [flow_vector hc ho ht,he,real_inner_smul_right,hs,hd,energy_mul Δ _ hr ht.1]
  have hx := (energy_pos Δ x.length hr).ne'
  have hy := (energy_pos Δ y.length hr).ne'
  field_simp

theorem step_valid : UnitRadius (1 / 256 : ℝ) := ⟨by norm_num,by norm_num⟩

/-- The endpoint row is placed one step outside the unit sphere. -/
theorem point_formula (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (n : ℕ) (x y : Word) :
    ⟪vector G Δ x, flow G Δ ((1 / 256) * (1 / 256)^n) (vector G Δ y)⟫_ℝ =
      (x.scale Δ)⁻¹ * energy Δ x.length 256 * Endpoint.pairing (spin G) Δ n x y := by
  have he : (256 : ℝ) * (1 / 256 * (1 / 256)^n) = (1 / 256)^n := by
    rw [← mul_assoc,show (256 : ℝ) * (1 / 256) = 1 by norm_num,one_mul]
  rw [point_dilate hc ho (by norm_num : (0 : ℝ) < 256)
    (scale_valid step_valid step_valid n),he]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
