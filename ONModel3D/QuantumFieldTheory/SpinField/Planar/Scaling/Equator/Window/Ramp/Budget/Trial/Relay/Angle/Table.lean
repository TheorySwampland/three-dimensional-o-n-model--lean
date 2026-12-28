module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Root

/-! A finite ferromagnetic graph with exactly two root angles. The
template offsets are separate characters of the inner and exterior tables.
Loops, including every bond of the tested table, are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian.Bridge (Graph)
open Thermal.Length.Wire.Pole (coordinates)

abbrev Vertex (V : Finset Site) := Option (Option ↥V)
abbrev Bond (C V : Finset Site) := ↥(incidentBonds (C ∪ V))

/-- The inner template uses the first root. Sites outside the update
region use the second root. The intervening spins retain their own angles. -/
def vertex (C V : Finset Site) (x : Site) : Vertex V :=
  if x ∈ C then none else if h : x ∈ V then some (some ⟨x,h⟩) else some none

def graph (C V : Finset Site) {β : ℝ} (hβ : 0 ≤ β) : Graph (Vertex V) (Bond C V) where
  left e := vertex C V e.val.1
  right e := vertex C V (target e.val)
  coupling _ := β
  nonneg _ := hβ

def dipole (V : Finset Site) : XY.Charge (Vertex V) :=
  XY.evaluation (some none) / XY.evaluation none

def spin (C : Finset Site) (y : Pattern 2 C) (x : Site) : Circle :=
  if h : x ∈ C then XY.point (y ⟨x,h⟩) else 1

def near (C V : Finset Site) (y : Pattern 2 C) (e : Bond C V) :=
  spin C y e.val.1 / spin C y (target e.val)

def far (C V : Finset Site) (σ : SpinConfiguration 2) : Bond C V → Circle :=
  XY.bondPhase (C ∪ V) σ

theorem near_aligned (C V : Finset Site) : near C V (aligned C) = 1 := by
  funext e
  have h (x) : spin C (aligned C) x = 1 := by simp [spin, aligned]
  simp [near, h]

theorem far_aligned (C V : Finset Site) : far C V XY.aligned = 1 :=
  XY.aligned_bondPhase _

theorem far_conjugate (C V : Finset Site) (σ : SpinConfiguration 2) :
    far C V (rotateConfig XY.spinConjugation σ) = (far C V σ)⁻¹ := by
  have h (x) : XY.outside (C ∪ V) (rotateConfig XY.spinConjugation σ) x =
      (XY.outside (C ∪ V) σ x)⁻¹ := by
    unfold XY.outside
    by_cases hx : x ∈ C ∪ V
    · simp [hx]
    · rw [ite_eq_right hx, ite_eq_right hx]
      exact XY.point_conjugation _
  funext e
  simp only [far, XY.bondPhase, h, Pi.inv_apply, inv_div, inv_div_inv]

theorem dipole_eval (V : Finset Site) (z : Circle) (a : ↥V → Circle) (b : Circle) :
    dipole V (coordinates ↥V (z,a,b)) = z :=
  show z * b / b = z from mul_div_cancel_right _ _

variable {β : ℝ} {C V : Finset Site}

private theorem vertex_eval (h : Disjoint C V) (σ : SpinConfiguration 2)
    (y : Pattern 2 C) (η : Pattern 2 V) (z b : Circle) (x : Site) :
    coordinates ↥V (z, XY.points ↥V η, b) (vertex C V x) *
        (spin C y x * XY.outside (C ∪ V) σ x) =
      XY.point (fillRegion V (fillRegion C (turn z σ) y) η x) * b := by
  by_cases hx : x ∈ C
  · have hv := Finset.disjoint_left.mp h hx
    simp [vertex, spin, XY.outside, fillRegion, hx, hv, coordinates, mul_comm]
  by_cases hv : x ∈ V
  · simp [vertex, spin, XY.outside, fillRegion, hx, hv, coordinates]
    rfl
  simp [vertex, spin, XY.outside, fillRegion, hx, hv, coordinates, turn]
  ac_rfl

theorem weight_eval (hβ : 0 ≤ β) (h : Disjoint C V) (σ : SpinConfiguration 2)
    (y : Pattern 2 C) (η : Pattern 2 V) (z b : Circle) :
    XY.angleWeight (graph C V hβ).charge (graph C V hβ).coupling (near C V y * far C V σ)
        (coordinates ↥V (z, XY.points ↥V η, b)) =
      boltzmann β (C ∪ V) (fillRegion V (fillRegion C (turn z σ) y) η) := by
  let F := fillRegion V (fillRegion C (turn z σ) y) η
  let θ := coordinates ↥V (z,XY.points ↥V η,b)
  have he (e : Bond C V) :
      (graph C V hβ).charge e θ * (near C V y * far C V σ) e =
        XY.point (F e.val.1) / XY.point (F (target e.val)) := by
    change θ (vertex C V e.val.1) / θ (vertex C V (target e.val)) *
      (spin C y e.val.1 / spin C y (target e.val) *
       (XY.outside (C ∪ V) σ e.val.1 / XY.outside (C ∪ V) σ (target e.val))) = _
    rw [div_mul_div_comm (spin C y e.val.1), div_mul_div_comm]
    unfold θ
    rw [vertex_eval h, vertex_eval h, mul_div_mul_right_eq_div]
  change XY.angleWeight _ _ _ θ = Real.exp (β * Pressure.energy _ _ F)
  rw [XY.angleWeight, Pressure.energy_apply, Finset.mul_sum]
  congr 1
  conv_rhs => rw [← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun e _ => by
    rw [he, bondValue_apply, XY.inner_eq]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle
end
