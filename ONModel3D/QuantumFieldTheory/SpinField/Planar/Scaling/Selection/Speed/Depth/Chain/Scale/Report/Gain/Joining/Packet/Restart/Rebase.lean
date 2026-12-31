module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Rebase.Reader

/-! Changing the field unit commutes with every finite update and retains the same almost sure orbit limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

namespace Restart

variable {A : Type} [Fintype A] {m n : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {μ : FieldLaw 2} {P Q U W : Reader A}
    {Δ a u κ δ r : ℝ}


open Letter.Packet.Sensor (Approaches step)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
variable {Q₀ : FieldLaw 2} {c : Spacing}

private theorem ext {X Y : Reader A} (h : X.law = Y.law) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

theorem iterate_rebase (Q₀ : FieldLaw 2) (c : Spacing) (Δ : ℝ)
    (K : Channel (width m) A) (U : Reader A) (n : ℕ) :
    (step Δ K)^[n] (rebase Q₀ c U) = rebase Q₀ c ((step Δ K)^[n] U) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact ext (funext (rebase_step _ _ _ _ _))

theorem limit_rebase (hg : 0 < gain Q₀)
    (hw : Approaches (Q₀.map fun ω => c.val • ω) (fun n => (step Δ K)^[n] U) W) :
    Approaches (normalizedLaw Q₀) (fun n => (step Δ K)^[n] (rebase Q₀ c U)) (rebase Q₀ c W) := by
  filter_upwards [(Radial.normed_preserves c hg).quasiMeasurePreserving.ae hw] with ω hω
  intro b
  simp only [iterate_rebase,rebase_law]
  exact hω b

theorem regular_rebase (Q₀ : FieldLaw 2) (c : Spacing) (hu : Meet.Restart.Regular U) :
    Meet.Restart.Regular (rebase Q₀ c U) :=
  fun b => (hu b).comp (continuous_const_smul _)

theorem turns_rebase (Q₀ : FieldLaw 2) (c : Spacing) (hu : Turns β U) :
    Turns β (rebase Q₀ c U) :=
  fun g ω i b => hu g ((c.val/gain Q₀) • ω) i b

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
