module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Debit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Small
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use both geometric decay over a long arm and the estimate on the actual law near its endpoint. The exponent is chosen before the probability space. -/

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

def Sharp (S : System Ω κ) (X O : Ω → Direction) (B R : ℝ) (n k j : ℕ)
    (ρ γ σ ε : ℝ) : Prop :=
  |coeff k (observed S B R O (S.transfer 0 n X) n)| ≤ exp (ε*j)*ρ^n ∧
  ∀ i < n, ∀ b h, h ≤ k →
    |coeff h (S.term B O i n b)| ≤ exp (ε*j)*ρ^(n-i) ∧
    |coeff h (S.term B O i n b)| ≤ exp (ε*j)*exp (γ * ((n-i:ℕ):ℝ) - σ*j)

structure Rate (ρ γ σ u c q : ℝ) : Prop where
  positive : 0 < c
  nonneg : 0 ≤ q
  decay : q < 1
  initial : ∀ j n : ℕ, u*j ≤ n → ρ^n ≤ exp (-c*j)
  interior : ∀ (j l : ℕ) {A x : ℝ}, 0 ≤ A → x ≤ A*ρ^l → x ≤ A*exp (γ*l-σ*j) →
    x ≤ A*exp (-c*j)*q^l

variable {u : ℝ}

theorem rate (hρ : 0 < ρ) (hρ' : ρ < 1) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hu : 0 < u) :
    ∃ c q, Rate ρ γ σ u c q := by
  obtain ⟨c,hc,q,hq,hq',ha,hb⟩ := interpolate hρ hρ' hγ hσ hu
  exact ⟨c,q,hc,hq.le,hq',ha,hb⟩

def coefficient (κ : Type) [Fintype κ] (k : ℕ) (q : ℝ) :=
  (Fintype.card κ:ℝ)*(k+1:ℝ)*(1-q)⁻¹

theorem Sharp.bound (hp : Rate ρ γ σ u c q) (h : Sharp S X O B R n k j ρ γ σ ε)
    (hn : u*j ≤ n) (hε : 0 ≤ ε) (hc : 4*ε ≤ c)
    (hl : ∀ i < n, ∀ b h, h ≤ k → |coeff h (S.column B R X i b)| ≤ exp (ε*j)) :
    |coeff k (observed S B R O X n)| ≤
      (1+coefficient κ k q)*exp (-(c/2)*j) := by
  have hs := h.1.trans (mul_le_mul_of_nonneg_left (hp.initial _ _ hn) (Real.exp_pos _).le)
  have he i hi b h₁ hh := hp.interior j (n-i) (Real.exp_pos _).le
    (h.2 i hi b h₁ hh).1 (h.2 i hi b h₁ hh).2
  have hq : 0 ≤ (1-q)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hp.decay.le)
  have hC : 0 ≤ coefficient κ k q := by unfold coefficient; positivity
  have ht := small_payment zero_le_one zero_le_one zero_le_one hC hε hc (j := j)
  simp only [one_mul,mul_one] at ht
  refine (sweep_all S B R O X n k hp.nonneg hp.decay (mul_nonneg (Real.exp_pos _).le
    (Real.exp_pos _).le) (Real.exp_pos _).le hs he hl).trans (le_trans ?_ ht)
  unfold coefficient
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
