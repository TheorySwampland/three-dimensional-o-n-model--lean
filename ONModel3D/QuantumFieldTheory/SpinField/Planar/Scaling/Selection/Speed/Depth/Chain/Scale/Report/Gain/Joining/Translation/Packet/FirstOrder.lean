module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.LaunchError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The observed and first activated sites lie inside the common magnetic region for every bounded test order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T T' : Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

variable {n j p ℓ : ℕ} {ω : ℕ → Finset Site → ℂ} {s c : ℝ}

theorem extent_two (g : Geometry m H r u δ) (k n : ℕ) :
    2*envelope m H k n ≤ extent m H k n := by
  have he : 0 ≤ envelope m H k n :=
    (Nat.cast_nonneg (α := ℝ) _).trans
      ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (envelope_bounds g k n).1)
  exact (mul_le_mul_of_nonneg_right (by linarith only [g.broad] : 2 ≤ (width m:ℝ)) he).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem start_inside (g : Geometry m H r u δ) (hm : M ⊆ Translation.window n)
    (hw : W ∈ Attach.starts (grid V g.positive.le) (seedRegister m M) V)
    (hk : W.card ≤ k) : inside W (extent m H k n) := by
  have hh : inside ((seedRegister m M).current 0) (envelope m H k n) := by
    rw [seed_current]
    exact fun x hx => (envelope_bounds g k n).2.2 x (hm hx)
  exact fun x hx => (near_norm (first_near g.positive.le hw hk hx)
    hh (envelope_bounds g k n).2.1).trans (extent_two g k n)

theorem marks_inside (g : Geometry m H r u δ) (hm : M ⊆ Translation.window n) (k : ℕ) :
    inside M (extent m H k n) := by
  intro x hx
  have he := (envelope_bounds g k n).2.2 x (hm hx)
  exact he.trans ((le_mul_of_one_le_left ((norm_nonneg _).trans he) one_le_two).trans
    (extent_two g k n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
