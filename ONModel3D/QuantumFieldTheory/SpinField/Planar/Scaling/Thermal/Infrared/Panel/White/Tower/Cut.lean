module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge

/-! Remove the edges between two finite observation regions. Both
retained laws use the original row temperature and free boundaries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open StatisticalMechanics.LayerBridge LayerBridge.Twist

def outer (b : Length.Band) (n : ℕ) :=
  XY.freeLaw b (box (128*(256*n)) \ box (128*n))

private theorem centered (r : ℕ) : move 0 (box r) = box r := by
  ext x
  simpa only [zero_add] using mem_move (Λ := box r) (0 : Site) x

theorem cut (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (b : Length.Band) (n : ℕ), 1 ≤ n →
      ∀ f w : SpinConfiguration 2 → ℝ, Continuous f → Continuous w →
      (∀ σ, 0 ≤ f σ) → (∀ σ, 0 ≤ w σ) →
      DependsOn f (box (32*n) : Set Site) →
      DependsOn w ((box (128*(256*n)) \ box (256*n)) : Set Site) →
      (∫ σ, f σ * w σ ∂(Spatial.reference b (256*n) 0).toMeasure) ≤
        K * (∫ σ, f σ ∂(Spatial.reference b n 0).toMeasure) *
          (∫ σ, w σ ∂(outer b n).toMeasure) := by
  obtain ⟨C,hC,h⟩ := heatedPinning ht
  refine ⟨max 1 (C*C),le_max_left ..,fun b n hn f w hf hw hnF hnW hF hW => ?_⟩
  let F : Bool → SpinConfiguration 2 → ℝ := fun i => if i then f else w
  have hb := (Length.in_band b.property).1.le
  obtain ⟨hin,hout⟩ := h b hb b.property.2 (32*n) (by omega)
  let R := 128 * (256*n)
  let r := 32*n
  have hR : 8*r ≤ R := by unfold R r; omega
  have hh := shells (r := r) (by unfold r; omega) hR
  have he := hh.estimate hb ⟨0,origin_mem _⟩ (C := fun _ => C) (fun _ => hC)
    (fun i => by cases i; exact hout R hR; exact hin)
    (F := F) (fun i => by cases i; exact hw; exact hf)
    (fun i => by cases i; exact hnW; exact hnF)
    (fun i => by
      cases i
      · simpa only [F,R,face,Bool.false_eq_true, ite_false, Finset.coe_sdiff,
          show 8*r = 256*n by unfold r; omega] using hW
      exact hF)
  simp only [Fintype.prod_bool,F,shell,ite_true,ite_false,Bool.false_eq_true,
    show 4*r = 128*n by unfold r; omega] at he
  rw [Spatial.reference,Spatial.reference,centered,centered,outer,XY.freeLaw,XY.freeLaw,
    XY.freeLaw,ContactGrid.aligned_exterior]
  refine he.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (integral_nonneg hnF)) (integral_nonneg hnW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end
