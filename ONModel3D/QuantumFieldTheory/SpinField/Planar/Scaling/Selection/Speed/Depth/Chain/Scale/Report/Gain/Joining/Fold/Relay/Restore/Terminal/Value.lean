module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Measured

/-! Realize the normalized readings by the point kernel or by the actual parent block on the same table of fine letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine width_combine one)
open Chain.Scale.Report.Gain.Carrier (reader)
open TreeJet (Kernel Model Measured)
open TreeJet.Replace (relocate)
open Meet.Mixing (mean)
open Survey (axis)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {S : Finset Site} {ψ : RealTest} {e : Tag.Gain} {ξ κ ζ : ℝ} {i : Fin 2}
    {T : Channel (width m) (A × Tag.Bits)} {P : Sensor (A × Tag.Bits) 0 L}
    {Q : Sensor (A × Tag.Bits) 0 (combine m L)} {v w : Letters (A × Tag.Bits)}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)}
local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z

theorem point_value (hP : Exchange.Reads ν ψ e ξ κ γ P v) (hD : 0 < D) (hζ : 0 < ζ)
    (x : ↥S) (i : Fin 2) :
    (Expense.pointKernel _ x).value P (normalized mark v D i) =
      relocate (center 0 L x.val) (raw ν P D i) := by
  rw [normalized_eq hP hD hζ]
  funext σ
  rw [Exchange.Axis.point_value]
  exact Exchange.Axis.shifted_mean hP.repeated x.val i _ σ

def onParent {I : Type} [Fintype I] [MeasurableSpace I]
    (f : Fin 2 → I → ℝ) (v : Letters I) (D : ℕ) (i : Fin 2) (x : Site)
    (u : TreeJet.Entry.Output I (0,{x})) :=
  normalized f v D i (u ⟨x,mem_singleton_self _⟩)

theorem parent_value (hc : Meet.Mixing.Interior T)
    (he : Q = (one P m (Meet.Terminal.rule hc)).output)
    (hQ : Exchange.Reads ν ψ e ξ κ γ Q w) (hD : 0 < D) (hζ : 0 < ζ)
    (h : TreeJet.Entry.support T (0,{x}) ⊆ S) (i : Fin 2) :
    (TreeJet.Entry.sample T _ h).value P (onParent mark w D i x) =
      relocate (center 0 (combine m L) x) (raw ν Q D i) := by
  funext σ
  rw [show onParent mark w D i x = fun u => normalized mark w D i
    (u ⟨x,mem_singleton_self _⟩) from rfl]
  rw [Exchange.Axis.block_value hc P h (normalized mark w D i) σ,← he,
    normalized_eq hQ hD hζ]
  exact Exchange.Axis.shifted_mean hQ.repeated x i _ σ

theorem raw_bounded (hP : Exchange.Reads ν ψ e ξ κ γ P v) (D : ℕ) (i : Fin 2) :
    IsBoundedObservable (raw ν P D i) :=
  (IsBoundedObservable.of_continuous (hP.admissible.1.vector.continuous i)).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
