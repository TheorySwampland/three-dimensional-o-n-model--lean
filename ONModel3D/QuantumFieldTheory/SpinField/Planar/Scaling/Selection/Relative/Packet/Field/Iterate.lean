module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Restrict

/-! The conditional output of every finite restart on the lattice
is exactly the corresponding field reader on the adjusted sample.
Unused children are marginalized before each private transition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory NonGaussian
open Meet.Restart (boxUnit box_factor Tight)
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A} {U : Reader A}

theorem push (hc : Meet.Mixing.Interior K) (Δ : ℝ) (U : Reader A) (ω : Field 2) :
    Tree.push (Meet.Terminal.rule hc) (U.sensor.read (Sensor.D Δ m ω)) =
      (Sensor.step Δ K U).sensor.read ω := by
  funext i
  rw [Sensor.step_read]
  exact Sensor.restrict (fun d => U.sensor.read (Sensor.D Δ m ω) (Tree.child m i d))
    (Meet.Terminal.cell hc)
      (fun _ _ he => Subtype.ext (congrArg (fun d : ↥(box m) => d.val) he)) K.rule

theorem push_iterate (hc : Meet.Mixing.Interior K) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hu : Tight U) (Δ : ℝ) (n L : ℕ) (σ : SpinConfiguration 2) :
    (Tree.push (Meet.Terminal.rule hc))^[n]
      ((Meet.Restart.sensor hu hS (boxUnit hν) L).read σ) =
    ((Sensor.step Δ K)^[n] U).sensor.read (adjusted ν S Δ m n L σ) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,adjusted,factor,one_smul,Meet.Restart.sensor,box_factor]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
      ← push hc,reduce hν hS]

theorem iterate (hc : Meet.Mixing.Interior K) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hu : Tight U) (Δ : ℝ) (n L : ℕ) (σ : SpinConfiguration 2) :
    (Tree.iterate (Meet.Terminal.rule hc) (Meet.Restart.sensor hu hS (boxUnit hν) L) n).output.read σ 0 =
    (((Sensor.step Δ K)^[n+1] U).law (adjusted ν S Δ m (n+1) L σ)) := by
  rw [Tree.iterate_read,push_iterate hc hν hS hu Δ,origin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
