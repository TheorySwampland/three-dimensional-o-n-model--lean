module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Pixel

/-! The actual charted magnetic sensor is measurable in its own pixels. There is no dependence on the extension of a finite spin pattern. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Sensor (D step)
open Stress
variable {m : ℕ} {H : Word A m → Law A} {p : Decoder Index A} {Δ : ℝ}

open Recovery.Layer.Band.Tree (child child_mem offset)
open Stress.Fixed.Construction.Mesh.Root
variable {i j : Index} {y z : Site} {x : Point 2} {n : ℕ}

open Experiment.Reading (shrink reciprocalWidth)
open Recovery.Strong.Mesh (field)
open Planar.Recovery (location)
variable {g : Index → SpinTest 2} {L : Finset Index} {a : Spacing}
    {S : LatticeFamily} {b : Spacing → Spacing}

def sensor (Δ : ℝ) (m n : ℕ) (p : Decoder Index A) (g : Index → SpinTest 2)
    (S : LatticeFamily) (b : Spacing → Spacing) (a : Spacing) (z : Site)
    (σ : SpinConfiguration 2) :=
  bottom Δ m p (values g (shrink Δ m (field S b a σ))) n z

theorem tree_measurable (Δ : ℝ) (m n : ℕ) (z : Site) :
    Measurable (fun x => tree Δ m x n z) := by
  apply Measurable.of_eval
  intro i
  simp only [tree_address]
  exact measurable_const.mul (measurable_pi_apply _)

theorem sensor_measurable (hS : IsRawField S) (x : A) :
    Measurable fun σ => (sensor Δ m n p g S b a z σ).mass x :=
  (p.measurable x).comp ((tree_measurable Δ m n z).comp ((measurable_values g).comp
    ((Experiment.Reading.measurable_shrink Δ m).comp (lattice_scaled hS b a).1)))

theorem pixel_read (hS : IsRawField S) (hi : i ∈ L) :
    DependsOn (fun σ => shrink Δ m (field S b a σ) (g (address m n z i))) (points m n z g L a) := by
  let f := Dilation.pull (reciprocalWidth m) (g (address m n z i))
  have he := local_lattice hS b a (evaluate (U := Function.support ⇑f)
    (f := f) (fun _ h => not_not.mp h))
  intro σ τ h
  change (factor Δ m)⁻¹ • field S b a σ f = (factor Δ m)⁻¹ • field S b a τ f
  refine congrArg ((factor Δ m)⁻¹ • ·) (@he σ τ ?_)
  intro x hx
  apply h x
  change location (pixelMesh m a) x ∈ region m n z g L
  rw [pixel_location]
  exact ⟨i,hi,hx⟩

theorem sensor_support (hS : IsRawField S) (hp : Uses p L) :
    DependsOn (sensor Δ m n p g S b a z) (points m n z g L a) := by
  intro σ τ h
  refine hp _ _ fun i hi => ?_
  rw [tree_address,tree_address]
  exact congrArg (_ * ·) (pixel_read (m := m) (n := n) (z := z) (g := g) (Δ := Δ) (b := b) hS hi h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
