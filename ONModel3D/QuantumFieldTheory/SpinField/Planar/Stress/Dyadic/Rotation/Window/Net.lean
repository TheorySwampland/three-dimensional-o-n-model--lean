module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Table

/-! # Specialization to the report table of a rotated net -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Grid (Marks Window)
open Real
variable {ν : Law} {R N M : ℝ} {k m : ℕ} {H : Marks}

def net (R : ℝ) (ω : Grid.Net.Public H) (i : Grid.Net.Index k M × Fin 2) : Sensor where
  length := R
  frame := ω.2.1
  height := H.height ω.2.2 i.1
  center := Grid.Net.center k R ω.1 ω.2.1 i.1
  label := i.2

theorem net_signal (W : Window) (ν : Law) (hk : 4 ≤ (k:ℝ)) (hR : 4 ≤ R) (hM : 1 ≤ M)
    (ω : Grid.Net.Public H) (i : Grid.Net.Index k M × Fin 2) :
    (net R ω i).signal W ν k = (Grid.Net.table W ν H k R M ω).signal i :=
  (net R ω i).signal_eq W (fun _ =>
    Grid.Net.weight_mem W ν hk hR hM ω.1 ω.2.1 i.1 (H.height ω.2.2 i.1) none)

theorem net_valid (hk : 4 ≤ (k:ℝ)) (hR : 4 ≤ R) (hM : 1 ≤ M) (he : 1010 * M ≤ exp N)
    (ω : Grid.Net.Public H) (i : Grid.Net.Index k M × Fin 2) : (net R ω i).Valid R N := by
  refine ⟨show R ≤ 2*R by linarith, show R ≤ 2*R by linarith,
    (H.range ω.2.2 i.1).2, ?_⟩
  refine (Grid.Net.center_bound (by linarith : 1 ≤ (k:ℝ)) (by linarith : 0 ≤ R)
    hM ω.1 ω.2.1 i.1).trans ?_
  nlinarith

private theorem net_move (R : ℝ) (x y : Point 2) (g u : SpinGroup 3)
    (ω : H.Ω) (i : Grid.Net.Index k M × Fin 2) :
    (net (H := H) R (x,g,ω) i).move (u*g⁻¹)
        (Root.offset y - turn (u*g⁻¹) (Root.offset x)) = net (H := H) R (y,u,ω) i := by
  have hv (z : Point 2) : turn (u * g⁻¹) (turn g z) = turn u z := by
    rw [← Grid.turn_mul, inv_mul_cancel_right]
  have hc : turn (u*g⁻¹) (Grid.Net.center k R x g i.1) +
      (Root.offset y - turn (u*g⁻¹) (Root.offset x)) = Grid.Net.center k R y u i.1 := by
    rw [Grid.Net.center, Grid.Net.center, Grid.turn_add, Grid.turn_smul, hv]
    abel
  simp only [net, Sensor.move, inv_mul_cancel_right, hc]

/-- Changing the public offset and orientation, with fixed marks, changes
every ordered magnetic moment by at most the report tolerance. -/
theorem Control.net_moments (h : Control ν R N) (hR : exp (2*N^5) ≤ R)
    (hq : PlaneBound ν R N m) (hm : (m:ℝ) ≤ 2*N) (W : Window)
    (hk : 4 ≤ (k:ℝ)) (hc : Sensor.cost W k ≤ exp N) (hM : 1 ≤ M)
    (he : 1010*M ≤ exp N) (x y : Point 2) (g u : SpinGroup 3) (ω : H.Ω) :
    Chain.Report.Moments ν (Grid.Net.table W ν H k R M (y,u,ω)).signal
      (Grid.Net.table W ν H k R M (x,g,ω)).signal m (exp (-(N^4))) := by
  have hr : 4 ≤ R := by linarith only [h.length_ge hR]
  have ht := h.sensor_moments hR hq hm W hk hc
    (net_valid hk hr hM he (H := H) (x,g,ω)) (u*g⁻¹)
    (Root.offset y - turn (u*g⁻¹) (Root.offset x))
  simp only [net_move, net_signal W ν hk hr hM] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
