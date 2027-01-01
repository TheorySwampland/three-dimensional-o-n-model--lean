module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Exact.Choice
import Mathlib.Tactic.Linarith

/-! The single common aperture choice supplies the four relative
identities of every measured node, at any mesh finer than the last
angular width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Exact

open Set Metric Real
open scoped Pointwise

variable {u w p q a b r t s : ℝ} {n j k N : ℕ} {e z : ℂ} {E F : Set ℂ}

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Time Filter
open Refined.Cell (InteriorExact ExteriorExact Dilates)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {f : ℝ → Set ℂ}

local notation "P" => planeNet G.net
local notation "I₀" => Ioo (1:ℝ) 2

open Fan (before after angle)
open Refined.Cell (Resolves tile algebra grid)
open Refined.Reading (ClosedPair Inside onRegion)
variable {c : ℝ}

local notation "U" => Fan.window k (multiplier t) n j
local notation "W" => Fan.parent (Fan.window k (multiplier t)) n j
local notation "E₀" => before p q (angle k n j) W
local notation "E₁" => after p q (angle k n j) (Fan.width k n) U

theorem Choice.pair (h : Choice M k N p q u t) (hn : n ≤ N)
    (d : Fan.Cut p q u (angle k n j) (Fan.width k n) U W) :
    ClosedPair M (outer q u t) E₀ E₁ := by
  have h₀ := h.valid n hn j false false
  have h₁ := h.valid n hn j true true
  have h₂ := h.valid n hn j true false
  have h₃ := h.valid n hn j false true
  simp only [piece,aperture,ite_true,ite_false,Bool.false_eq_true,add_zero] at h₀ h₁ h₂ h₃
  exact ⟨h₀.first,h₁.first,by rw [d.common]; exact h₂.first,by rw [d.whole]; exact h₃.first⟩

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {x Ω : H} {l : Finset (Finset ι) → ℝ}

local notation "X" => outer q u t

theorem Choice.charge [TopologicalSpace.SeparableSpace H]
    (h : Choice M k N p q u t) (hs : Fan.Strip p q u)
    (hk : 0 < k) (hc : c ≤ 1/16) (hh : Fan.Height k N c u)
    (hn : n ≤ N) (hj : j < count k n) (g : Cell.Chart M X D)
    (ht : Parity.Tested (algebra M X D) x Ω (Cell.apart (tile X D) (3*(b/8))) l)
    (hb : 0 < b) (ha : b ≤ Fan.width k N) (hf : Cell.Fine (tile X D) (b/8))
    (d : Resolves X D E₀) (e : Resolves X D E₁)
    (hi : Inside M X x Ω (ball 0 q)) :
    let y := onRegion M X D x Ω (grid (tile X D) b) l
    Section.charge M x Ω (E₀ ∩ E₁) (E₁ \ closure E₀) (E₀ \ closure E₁) =
      y (U ∩ Fan.region p q (angle k n (j+1))) + y (W ∩ Fan.region p q (angle k n j)) -
        y (U ∩ Fan.region p q (angle k n j)) - y (W ∩ Fan.region p q (angle k n (j+1))) := by
  have hy : b ≤ Fan.width k n := ha.trans ((Fan.width_eq k hn).trans_le
    (mul_le_of_le_one_right (Fan.positive hk n).le (Fan.relative_mem N n).2))
  have hl := Fan.panel hs hk hc hh hn hj (multiplier_range h.index).1
  rw [Fan.next]
  exact hl.charge g ht hb hy hf d e (h.pair hn hl.toCut) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Exact
end
