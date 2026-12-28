module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cycle

/-! Identify the real loop density as a planar graph weight. The angular
pinning integrals consequently evaluate the actual open transfer paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cycle

open StatisticalMechanics NonGaussian Threshold MeasureTheory
open PhaseDiagram.XY (points points_preserving product inner_eq)
open LayerBridge.Twist (graphWeight pinned fixAngles quarter)
open FixedCenter.Large
open LeeYang (prior)
open Susceptibility.Ray (axes)

variable {B : Finset Site} {m : ℕ}

abbrev angular (B : Finset Site) (m : ℕ) :=
  graphWeight (Cylinder.first (graph B).left (m+1))
    (Cylinder.second (graph B).right (m+1)) (fun _ => betaChi)

theorem cast_loop (s : Fin (m+2) → Pattern 2 B) :
    (loop s : ℂ) = Charge.ring (link B 0) (m+1) s := by
  simp only [loop, Charge.ring, Complex.ofReal_prod, cast_realLink]

theorem angular_eq (σ : Fin (m+2) × ↥B → Spin 2) :
    angular B m (points _ σ) = loop (Function.curry σ) := by
  let u := Cylinder.first (graph B).left (m+1)
  let v := Cylinder.second (graph B).right (m+1)
  have hw : angular B m (points _ σ) =
      Real.exp (LayerBridge.Capacity.exchange u v (fun _ => betaChi) σ) := by
    simp only [LayerBridge.Capacity.exchange, inner_eq]
    rfl
  have hz : (fun _ : (Fin (m + 2) × ↥(PhaseDiagram.XY.Current.internalBonds B)) ⊕
      (Fin (m + 2) × ↥B) => (0 : ℝ)) = Cylinder.longitudinal 0 := by
    funext l
    cases l <;> rfl
  apply Complex.ofReal_injective
  rw [hw, Complex.ofReal_exp, ← Cylinder.total_zero (i := 0) (j := 1), hz, cast_loop,
    link, Charge.ring_layer]
  unfold u v
  rw [Cylinder.total_closed]
  refine congrArg Complex.exp (Finset.sum_congr rfl fun k _ => ?_)
  rw [potential_eq, vertical_eq, add_comm]

theorem angular_integral (B : Finset Site) (m : ℕ) :
    (∫ z, angular B m z ∂product _) = Charge.cycle (prior ↥B 2) (link B 0) m := by
  rw [← (points_preserving _).integral_comp (points _).measurableEmbedding]
  simp only [angular_eq]
  rw [Cylinder.integral_curry (C := Fin (m+2)) (I := ↥B) (N := 2) loop]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [cast_loop]
  exact Charge.integral_ring (Charge.layerKernel_hermitian betaChi_pos.le _ _)
    (step_positive B 0) m

def plate (B : Finset Site) (i : Fin (m+2)) : Finset (Fin (m+2) × ↥B) :=
  Finset.univ.filter fun p => p.1 = i

theorem pinned_plate (i : Fin (m+2)) (z : Circle) :
    pinned (plate B i) (angular B m) (fun _ => z) =
      arcZ m (fixed B z) (fixed B z) := by
  rw [pinned, ← (points_preserving _).integral_comp (points _).measurableEmbedding]
  refine Eq.trans ?_ ((Cylinder.integral_curry (C := Fin (m+2)) (I := ↥B) (N := 2)
    (fun s => loop (pin i (fixed B z) s))).trans (loop_pin _ _))
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he : fixAngles (plate B i) (fun _ => z) (points _ σ) =
      points _ (Function.uncurry (pin i (fixed B z) (Function.curry σ))) := by
    funext p
    change (if p ∈ plate B i then z else PhaseDiagram.XY.point (σ p)) =
      PhaseDiagram.XY.point (pin i (fixed B z) (Function.curry σ) p.1 p.2)
    by_cases h : p.1 = i <;> simp [plate, pin, h, fixed, Function.curry]
  dsimp only
  rw [he, angular_eq]
  rfl

theorem pinned_pair (i : Fin (m+2)) (hi : i ≠ 0) :
    pinned (plate B 0 ∪ plate B i) (angular B m)
      (fun p => if p.1 = 0 then 1 else quarter) =
      ∫ s, loop (pin 0 (fixed B 1) (pin i (fixed B quarter) s))
        ∂Measure.pi fun _ : Fin (m+2) => prior ↥B 2 := by
  rw [pinned, ← (points_preserving _).integral_comp (points _).measurableEmbedding]
  refine Eq.trans ?_ (Cylinder.integral_curry (C := Fin (m+2)) (I := ↥B) (N := 2)
    (fun s => loop (pin 0 (fixed B 1) (pin i (fixed B quarter) s))))
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he : fixAngles (plate B 0 ∪ plate B i) (fun p => if p.1 = 0 then 1 else quarter)
      (points _ σ) = points _ (Function.uncurry
        (pin 0 (fixed B 1) (pin i (fixed B quarter) (Function.curry σ)))) := by
    funext p
    change (if p ∈ plate B 0 ∪ plate B i then (if p.1 = 0 then 1 else quarter)
        else PhaseDiagram.XY.point (σ p)) =
      PhaseDiagram.XY.point
        (pin 0 (fixed B 1) (pin i (fixed B quarter) (Function.curry σ)) p.1 p.2)
    by_cases h : p.1 = 0
    · simp [plate, pin, h, fixed]
    by_cases h' : p.1 = i
    · simp [plate, pin, h', hi, fixed]
    simp [plate, pin, h, h', Function.curry]
  dsimp only
  rw [he, angular_eq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cycle
end
