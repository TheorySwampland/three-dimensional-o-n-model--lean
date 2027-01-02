module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The three exterior terms and the vacuum subtraction share one numerical upper bound independent of the chosen auxiliary algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Cut (outer)
open Refined.Blend (Growth)
open scoped Topology ENNReal Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {P Q R X L B : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {p c : ℂ} {s t a b r i o d C ε : ℝ}

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

open Cap.Local (Ladder rail)
open Refined.Form (exterior)
open Cap.Belt (Paid gaps)

theorem Chain.polynomial [TopologicalSpace.SeparableSpace H]
    (p : Chain P Q R Ω C) (hC : 0 ≤ C) (w : Vacuum Ω) (l : Ladder P Q R Ω)
    (h : Paid Ω P Q R) (hl : R ≤ B) (hi : M ∅ ≤ P) (hd : 6*C+14 ≤ d) :
    Blend.Polynomial B Ω (fun x => Window.head P Q R M x Ω) d 31 := by
  intro u hu Y hy hn hx
  have ht := l.paid w h ⟨Y,anti hl hy,rfl⟩ hx
  have h₁ := abs_le.mp ((p.inner.mono (l.last.trans hl)).exterior
    hC l.first (l.last.trans hl) w.unit hu hy hn hx ht.left)
  have h₂ := abs_le.mp ((p.outer.mono hl).exterior hC l.last hl w.unit hu hy hn hx ht.right)
  have h₃ := abs_le.mp ((p.full.mono hl).exterior hC (l.first.trans l.last) hl w.unit hu hy hn hx
    (ht.left.mono hx le_rfl (anti l.last)))
  have h₄ := Blend.read_bound w.unit
    (anti (hi.trans (l.first.trans (l.last.trans hl))) hy) hn hx
  have h₅ := abs_le.mp ((p.gaps_le hC w.unit l h).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := 31) hu)))
  have hv : u ≤ u^31 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hu (by decide : 1 ≤ (31:ℕ)))
  have hw := mul_le_mul_of_nonneg_right hd (pow_nonneg (zero_le_one.trans hu) 31)
  dsimp only [Window.head]
  rw [rail,hx,one_pow,one_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,hv,hw,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
