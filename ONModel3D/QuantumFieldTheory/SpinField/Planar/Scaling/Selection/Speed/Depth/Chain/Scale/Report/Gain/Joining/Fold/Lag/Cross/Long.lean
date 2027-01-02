module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Panel
import Mathlib.Tactic.Positivity

/-! Take a uniform bound on the original outer templates and use their individual axis separations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Critical Filter Finset Reference Network PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open TreeJet (late table Baseline Consistent)
open Relay
open Real (exp)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K N j m B i n s k : ℕ} {F : Flow.Frame κ} {b : Book κ} {Q : Channel (width m) A}
    {p : Site} {R ρ r : Spacing} {ε M : ℝ}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {T : ℕ → ℕ}
    {lab : Fin 2 → A → ℝ} {x y : X}
    {V : ∀ j : ℕ, Recovery.Letter.Word A (j^2) → Direction}
open Recovery.Letter (Word)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def length (b : Book κ) := ∑ z, ∑ w : (b.outer z).support, w.val.val.length

def weight (b : Book κ) := ∑ z, ∑ w : (b.outer z).support, |Compare.weight b z w|

theorem length_le (b : Book κ) (z : κ) (w : (b.outer z).support) :
    w.val.val.length ≤ length b := by
  let f (z : κ) (w : (b.outer z).support) := w.val.val.length
  exact (single_le_sum (f := f z) (fun _ _ => Nat.zero_le _) (mem_univ w)).trans
    (single_le_sum (f := fun c => ∑ w, f c w) (fun _ _ => Nat.zero_le _) (mem_univ z))

theorem weight_le (b : Book κ) (z : κ) :
    ∑ w : (b.outer z).support, |Compare.weight b z w| ≤ weight b :=
  single_le_sum (f := fun c => ∑ w : (b.outer c).support, |Compare.weight b c w|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ z)

theorem height (he : F.ends = b.ends) :
    Layout.height b.unit (Axis.scale F i j) = Lag.Panel.distance F i j := by
  rw [Base.distance_val,he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
