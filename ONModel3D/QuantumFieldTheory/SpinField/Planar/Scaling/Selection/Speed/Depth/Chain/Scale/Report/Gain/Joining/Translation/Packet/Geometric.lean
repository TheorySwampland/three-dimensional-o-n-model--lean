module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Cutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same loss budget controls the covered prefix, the two late tails, and undoing the real normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z Z' : Tilt A} {T : ℕ → Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

variable {n j p ℓ : ℕ} {ω : ℕ → Finset Site → ℂ} {s c : ℝ}

variable {a : ℕ} {ρ d : ℝ} {U : ℕ → Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Real (log)
variable {N' L : ℕ} {τ γ : ℝ}

open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {q : ℕ} {x x' y y' : ℂ → ℂ}

theorem Cutoff.compare (h : Cutoff C d c γ q) (hC : 1 ≤ C) (hN : q ≤ N)
    (hB : 1 ≤ B) (hc : 0 < c) (he : 0 ≤ E)
    (hx : DifferentiableOn ℂ x (ball 0 ρ)) (hx' : DifferentiableOn ℂ x' (ball 0 ρ))
    (hy : Cut ρ B c (N/q) 0 x y) (hy' : Cut ρ B c (N/q) 0 x' y')
    (hr : 0 < R) (hs : R < ρ) (h₁ : R ≤ 1) (h₂ : B*R ≤ c/2)
    (hi : i ≤ k) (hp : |jet y i - jet y' i| ≤ C^(N/q/4)*(E*exp (-d*N))) :
    |jet x i - jet x' i| ≤ (2*(B/R^k)+E)*exp (-γ*N) := by
  have hn : 0+1 ≤ N/q := (Nat.le_div_iff_mul_le h.count).mpr (by simpa using hN)
  have htail := mul_le_mul_of_nonneg_left (h.tail hN) (by positivity : 0 ≤ B/R^k)
  have hh := (hy.jet hB hc hx hn hr hs h₁ h₂ hi).trans htail
  have hh' := (hy'.jet hB hc hx' hn hr hs h₁ h₂ hi).trans htail
  rw [mul_left_comm] at hp
  have hmid := hp.trans (mul_le_mul_of_nonneg_left (h.bound hC N) he)
  refine (abs_sub_le _ (jet y i) _).trans ((add_le_add hh
    ((abs_sub_le _ (jet y' i) _).trans (add_le_add hmid ((abs_sub_comm ..).trans_le hh')))).trans_eq ?_)
  ring

omit [Fintype A] [Nonempty A] in
theorem recover_error (hg : 0 < γ) (hb : B*ρ ≤ γ/2)
    (he : 0 ≤ E) (hn : n+1 ≤ N)
    (h : |jet (Z.mean ∅ (scaled B ρ n F)) i - jet (Z'.mean ∅ (scaled B ρ n F)) i| ≤
      E*exp (-γ*N)) :
    |jet (Z.mean ∅ F) i - jet (Z'.mean ∅ F) i| ≤ E*exp (-(γ/2)*N) := by
  rw [recover_mean Z F B ρ n,recover_mean Z' F B ρ n,jet_const,jet_const,
    ← mul_sub,abs_mul,price,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ he
  rw [Real.exp_le_exp]
  have hl : (n:ℝ)+1 ≤ N := by exact_mod_cast hn
  linarith only [mul_le_mul hb hl (by positivity) (half_pos hg).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
