module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Plain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Use the integer location of the unit axis and the natural floors of the two physical reference lengths on the same fine mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open Critical Network Filter Reference PowerSeries WordJet
open Meet (PositiveScale depth window)
open Selection.Path Selection.Path.Series Meet.Resolvent
open Network.Flow (Frame Wide)
open Network.Flow.Mark (Book)
open Real (exp)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {s k n j m : ℕ} {a : ℤ} {x : X} {l : Filter ℕ} {w : ℕ → ℝ}

open Lag (pairSites pairTest)
open Survey (axis)
open Relay.Positive (divisor)

theorem zero (F : Frame κ) (l : ℕ) : Collision.cell (Signal.step F l) 0 = 0 := by
  funext i
  change ⌊(0:ℝ)/(Signal.step F l).val⌋ = (0:ℤ)
  rw [zero_div,Int.floor_zero]

theorem one {D : ℕ} (hF : F.period = D) (l : ℕ) :
    Collision.cell (Signal.step F l) (Pi.single 0 1) = axis (D^l) := by
  funext i
  change ⌊(Pi.single 0 1 : QFTInfra.Foundation.Point 2) i/(F.period^l)⁻¹⌋ = axis (D^l) i
  rw [hF,div_inv_eq_mul]
  by_cases hi : i = 0
  · subst i
    rw [axis,Pi.single_eq_same,Pi.single_eq_same,one_mul,← Nat.cast_pow,Int.floor_natCast]
  rw [axis,Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hi,zero_mul,Int.floor_zero]

theorem ordinary {l : ℕ} (hl : (l:ℤ) = (j:ℤ)+a) (F : Frame κ) :
    ⌊F.ends.unit.val/(Signal.step F l).val⌋₊ = distance F j a 0 := by
  change ⌊F.ends.unit.val/(F.period^l)⁻¹⌋₊ =
    ⌊F.period^((j:ℤ)+a)*((F.period^0)⁻¹*F.ends.unit.val)⌋₊
  rw [← hl,zpow_natCast,pow_zero,inv_one,one_mul,div_inv_eq_mul,mul_comm]

theorem shorter {l : ℕ} (hl : (l:ℤ) = (j:ℤ)+a) (F : Frame κ) (m : ℕ) (i : Fin 2) :
    ⌊(first F m i).val/(Signal.step F l).val⌋₊ =
      distance F j a (if i = 0 then 0 else m) := by
  rw [first]
  split
  · exact ordinary hl F
  change ⌊((F.finer m).val*F.ends.unit.val)/(F.period^l)⁻¹⌋₊ = _
  rw [distance,← hl,zpow_natCast,div_inv_eq_mul,mul_comm]

def numerator (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (D : ℕ) :=
  Lag.read U s j x (fun z => C (pairTest mark D z))

def measured (F : Frame κ) (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (a : ℤ) (m D : ℕ) (i : Fin 2) : Direction :=
  numerator mark U s j x D *
    (weight F mark U s j x a (if i = 0 then 0 else m) * weight F mark U s j x a 0)

theorem two (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s j : ℕ)
    (x : X) (D d e : ℕ) :
    Lag.read U s j x (fun z : ↥(pairSites D) → A =>
      Lag.Puncture.original mark U s j x (0,d,0) (z ⟨0,by simp [pairSites]⟩) *
      Lag.Puncture.original mark U s j x (axis D,e,0) (z ⟨axis D,by simp [pairSites]⟩)) =
      numerator mark U s j x D * (divisor mark U s (-(j:ℤ)) x d * divisor mark U s (-(j:ℤ)) x e) := by
  simp only [Lag.read,Lag.Puncture.original,Exchange.Lift.read,numerator,pairTest,map_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
