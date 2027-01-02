module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Subchart.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Reading
import Mathlib.Tactic.Ring

/-! The exact single-region reading on the restricted chart is
the sum of one local head and one signed edge on the common
envelope. Both terms have their original physical definitions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Subchart

open Set Metric
open Refined.Cell (tile algebra pack index Resolves Fine)
open Refined.Transverse (Circles)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {A V E T : Set ℂ} {r b u : ℝ} {j : Finset ι} {S : Finset (Finset ι)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {f : Finset (Finset ι) → ℝ}

open Refined.Cell (envelope grid)
open Refined.Refinement (restrict)

variable {I O : Set ℂ}
local notation "A₀" => envelope u
local notation "D₀" => clip V D
local notation "L" => tile V D₀
local notation "J" => index V D₀

theorem Display.side (a : Display M Ω u b D) (h : Resolves A₀ D V)
    (hi : I ⊆ E) (ho : E ⊆ O) (hv : O ⊆ V) (d : Resolves A₀ D I)
    (k : Parity.Tested (algebra M V D₀) x Ω (Cell.apart L (3*(b/8))) f)
    (P Q R : VonNeumannAlgebra H) :
    Local.side (algebra M V D₀) (J E \ J I) (J O \ J E) P Q R (grid L b) x Ω f =
      Window.head P Q R M x Ω +
        Window.read u b E D (restrict (index A₀ D (O \ closure I)) f) := by
  have hh : algebra M V D₀ ∅ = M ∅ := by simp [algebra,Cell.pack]
  rw [a.read h hi ho hv d k,Local.side,hh,Window.head,indexed h (ho.trans hv),
    indexed h (hi.trans (ho.trans hv)),indexed h hv]
  ring

variable [TopologicalSpace.SeparableSpace H]

theorem Display.reading (a : Display M Ω u b D) (h : Resolves A₀ D V)
    (hi : I ⊆ E) (ho : E ⊆ O) (hv : O ⊆ V)
    (d : Resolves A₀ D I) (e : Resolves A₀ D E) (o : Resolves A₀ D O)
    (g : Cell.Chart M V D₀)
    (k : Parity.Tested (algebra M V D₀) x Ω (Cell.apart L (3*(b/8))) f)
    (n : Belt.Nested (algebra M V D₀) (J I) (J E) (J O))
    (l : Parity.Far (Cell.apart L (3*(b/8))) (grid L b) (J I) (J E)ᶜ)
    (r : Parity.Far (Cell.apart L (3*(b/8))) (grid L b) (J O)ᶜ (J E \ J I))
    (m : Reading.Inside M V x Ω E) :
    Reading.onRegion M V D₀ x Ω (grid L b) f E =
      Window.head (M I) (M E) (M O) M x Ω +
        Window.read u b E D (restrict (index A₀ D (O \ closure I)) f) := by
  have e₀ := resolves h e (ho.trans hv)
  have hh := (Local.readings n k l r (m.indexed g e₀)).1
  rw [(resolves h d (hi.trans (ho.trans hv))).algebra_eq g,e₀.algebra_eq g,
    (resolves h o hv).algebra_eq g] at hh
  exact hh.trans (a.side h hi ho hv d k _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Subchart
end
