module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart.Position

/-! The moving direction at any fixed integer offset tends to the original detector direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Filter Reference Meet Actual
open Meet.Posterior Meet.Resolvent Meet.Trajectory
open scoped Topology Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} {r : Row B X} {D D' : Detector A X}
    {g : Filter ℕ} [g.NeBot] {n : ℕ → ℕ} {q : Letters A} {z : ℕ → ℤ → Letters A}
    {Q : Reading.Sample B q} {Z₀ : ∀ s j, Reading.Sample B (z s j)}
    {t : Base ℕ X (E →L[ℝ] ℝ)}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))}

set_option maxHeartbeats 1200000 in
theorem direction (ha : Layer.Word.Approach g n t Z₀
      (r.forward D') (r.posterior Q.law) Q Q.law)
    (hr : Compare.Response g n t B.mass (B.cylinders.operator D) R)
    (hn : Tendsto n g atTop) (hd : r.forward D = FormalMultilinearSeries.id ℝ X 0)
    (hs : ∀ x, first (r.forward D') x = x) (j : ℤ) (y : X) :
    Tendsto (fun s => Window.direction R (fun _ => j) s 1 (fun _ => y)) g (𝓝 y) := by
  have he := Row.equilibrium Q r D D' (fun x => by
    change first (r.forward D) x = x
    rw [hd,first_apply,FormalMultilinearSeries.id_apply_one]) hs
  obtain ⟨δ,hδ,hd'⟩ := ha.linear
  obtain ⟨P,hP,hS⟩ := ha.limits.orbit hr he.split he.positive he.contraction he.detects
    hn hδ hd' (t.growth ha.bound ha.forward ha.posterior)
  have h := Kernel.normalized hn hr hP hS
  have h₀ : (P j 1 (fun _ => y)).1 = y := by
    rw [hP.linear]
    change Kernel.variation P 0 1 (fun _ => y) = y
    rw [Actual.Chart.start h Q.law_one hd,FormalMultilinearSeries.id_apply_one]
  have hlim := (continuous_fst.tendsto _).comp (hP.limit j 1 (fun _ => y))
  rw [h₀] at hlim
  exact hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
