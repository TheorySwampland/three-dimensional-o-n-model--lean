module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same information bound controls both the vacuum subtraction and the exterior term for a prepared state. -/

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

theorem Price.vacuum (h : Price B Ω Q.commutant P C) (hp : P ≤ Q) (hΩ : ‖Ω‖ = 1)
    (hi : FiniteInfo Ω P Q.commutant) : mutualInfo Ω P Q.commutant ≤ C := by
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  have ha : Apart Q.commutant P := anti hp
  have he := h 1 le_rfl 1 (one_mem _) (by rw [CStarRing.norm_one]; exact Real.one_le_exp zero_le_one)
  rw [one_apply_eq_self,one_pow,mul_one] at he
  rw [← mutual_swap hΩ ha]
  exact he hΩ (hi.swap hΩ ha.symm)

theorem Price.exterior (h : Price B Ω Q.commutant P C) (hC : 0 ≤ C)
    (hp : P ≤ Q) (hq : Q ≤ B) (hΩ : ‖Ω‖ = 1) {Y : H →L[ℂ] H}
    (hs : 1 ≤ s) (hy : Y ∈ B.commutant) (hn : ‖Y‖ ≤ Real.exp s)
    (hx : ‖Y Ω‖ = 1) (hi : FiniteInfo (Y Ω) P Q.commutant) :
    |Form.exterior P Q (Y Ω) Ω| ≤ (C+4)*s^31 := by
  have ha : Apart Q.commutant P := anti hp
  have hm := h s hs Y hy hn hx (hi.swap hx ha.symm)
  rw [mutual_swap hx ha] at hm
  have hu := mutual_nonneg hx P Q.commutant
  have h₁ := Blend.read_bound hΩ (anti (hp.trans hq) hy) hn hx
  have h₂ := Blend.read_bound hΩ (anti hq hy) hn hx
  have h₃ := Blend.read_bound hΩ (anti ((truncateRail_le Q P).trans hq) hy) hn hx
  have hv : s ≤ s^31 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hs (by decide : 1 ≤ (31:ℕ)))
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : 30 ≤ (31:ℕ))) hC
  rw [Form.exterior,Read.Mix.value_unit hx,abs_le]
  constructor <;> linarith only [hm,hu,h₁,h₂,h₃,hv,hw,hs]

theorem Chain.gaps_le (p : Chain P Q R Ω C) (hC : 0 ≤ C) (hΩ : ‖Ω‖ = 1)
    (l : Ladder P Q R Ω) (h : Paid Ω P Q R) : |gaps Ω P Q R| ≤ 3*C := by
  have h₁ := p.inner.vacuum l.first hΩ h.left
  have h₂ := p.outer.vacuum l.last hΩ h.right
  have h₃ := p.full.vacuum (l.first.trans l.last) hΩ (h.left.mono hΩ le_rfl (anti l.last))
  rw [gaps,abs_le]
  constructor <;> linarith only [hC,h₁,h₂,h₃,mutual_nonneg hΩ P Q.commutant,
    mutual_nonneg hΩ Q R.commutant,mutual_nonneg hΩ P R.commutant]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
