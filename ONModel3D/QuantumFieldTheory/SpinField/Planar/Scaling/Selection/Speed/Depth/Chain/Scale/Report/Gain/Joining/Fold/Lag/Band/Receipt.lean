module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge both returns to the untruncated measurements at the tested physical depth. The resulting rate is uniform in the atom space and in the number of child sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ]
    {K j k h i n : ℕ} {a δ P C : ℝ}
open PowerSeries WordJet
open Relay (System)

variable {Ω : Type} [Fintype Ω] {S : System Ω κ} {X O : Ω → Direction}
    {B R ρ γ σ ε c q : ℝ}
variable {I Y : Type} [Fintype Y] [Nonempty Y]
    {P₀ : I → System Ω κ} {F₀ : I → Ω → Direction}
    {W : I → Bool → ℝ} {y : Y → I} {v v' u : ℝ}

def discount (c : ℝ) := min (1/2) (c/4)

theorem discount_pos (hc : 0 < c) : 0 < discount c := lt_min (by norm_num) (by positivity)

theorem receipt (κ : Type) [Fintype κ] (k : ℕ) (q : ℝ) (hc : 0 < c) :
    ∀ᶠ j : ℕ in atTop, 4*exp (-1*j) + (1+coefficient κ k q)*exp (-(c/2)*j)
       ≤ exp (-discount c*j) := by
  have h₁ : -1 < -discount c := by
    unfold discount
    linarith only [min_le_left (1/2:ℝ) (c/4)]
  have h₂ : -(c/2) < -discount c := by
    unfold discount
    linarith only [min_le_right (1/2:ℝ) (c/4),hc]
  have ht : 0 < (1/2:ℝ) := by norm_num
  filter_upwards [factor h₁ ht 4,factor h₂ ht (1+coefficient κ k q)] with j ha hb
  exact (add_le_add ha hb).trans_eq (by ring)

theorem Tested.price (h : Tested P₀ F₀ B R n k j ρ γ σ ε W y)
    (hp : Rate ρ γ σ u c q) (hn : u*j ≤ n) (hε : 0 ≤ ε) (hc : 4*ε ≤ c)
    (hl : ∀ m : Y, ∀ i < n, ∀ b h, h ≤ k →
      |coeff h ((P₀ (y m)).column B R (F₀ (y m)) i b)| ≤ exp (ε*j))
    (hv : Matched W y v v' (exp (-1*j)))
    (hr : 4*exp (-1*j) + (1+coefficient κ k q)*exp (-(c/2)*j) ≤ exp (-discount c*j)) :
    |v'-v| ≤ exp (-discount c*j) :=
  (abs_sub_comm ..).trans_le ((h.compare hp hn hε hc hl hv).trans hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
