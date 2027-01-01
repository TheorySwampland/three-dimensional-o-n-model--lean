module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On the unshortened and shortened windows the seventh derivative
has a common polynomial bound, with constants independent of the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

variable {T : Design F.ν G} {X : Choice T m p C}
  {A N P Q t₀ d₀ : ℝ}

variable {τ : Rates} {σ μ : ℝ}


def pairPower (T : Design ν G) (m : ℕ) := max (gatePower T m) (nearPower T m)
def pairFee {T : Design ν G} (X : Choice T m p C) (D H : ℝ) :=
  max (gateFee X D H) (shortFee X D H)

theorem pair_one (T : Design ν G) (m : ℕ) : 1 ≤ pairPower T m :=
  (gate_one ..).trans (le_max_left ..)

theorem Stage.both (h : Stage F X τ M B a q₀ H) (hD : 1 ≤ D)
    (hB : B ∈ Icc (1/2:ℝ) 10) (hd : Range B 1 L c x (τ.b_f*M/100))
    (hℓ : 10^4 ≤ ℓ) (ht : ℓ^2 ≤ L) (hc : ‖c‖ ≤ ℓ/10^4) (hx : ‖x‖ ≤ ℓ/10^4)
    (hq : ContDiff ℝ ∞ (Function.uncurry q)) (hs : Shape B 1 L c (q r))
    (hj : ∀ b, Limits B b D q r m) (hg : Test B x g)
    (i : Fin 3) (hk : k+1 ≤ m) (v : Fin k → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    let C := pairFee X D H*a^2*L^pairPower T m
    |iteratedFDeriv ℝ k (fun t => read F (band τ M) (q t) g i) r v| ≤ C ∧
    |iteratedFDeriv ℝ k (fun t => read F (shrink (band τ M) ℓ) (q t) g i) r v| ≤ C := by
  intro C'
  have hp : 4*p ≤ 1 := by linarith only [X.p_range.2,T.small.2]
  have hf := (h.full hD one_pos hp hd hq hs (hj _) hg (Or.inl (Weight.one ..)) i hk v hv).trans
    (gate_price X hD h.price hB hd.size hℓ ht hc hx a)
  have hh := h.short hD hB hd hℓ ht hq (shape_short hs hB hℓ ht hc)
    (hj _) hg i hk v hv
  have h₁ := zero_lt_one.trans_le hd.size
  have h₂ : 1 ≤ ℓ := by linarith only [hℓ]
  have h₃ := (le_self_pow₀ h₂ (by norm_num : (2:ℕ) ≠ 0)).trans ht
  have h₄ := gate_pos X hD h.price
  have h₅ := short_pos X hD h.price
  have h₆ : 0 ≤ pairFee X D H := h₄.le.trans (le_max_left ..)
  constructor
  · rw [show (fun t => read F (band τ M) (q t) g i) =
      observe F (band τ M) q g (fun _ => 1) i from funext fun _ => (read_one ..).symm]
    exact hf.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
      (rpow_le_rpow_of_exponent_le hd.size (le_max_left ..)) (rpow_nonneg h₁.le _)
      (mul_nonneg h₆ (sq_nonneg _)))
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
    ((rpow_le_rpow (zero_le_one.trans h₂) h₃ (zero_le_one.trans (near_one ..))).trans
      (rpow_le_rpow_of_exponent_le hd.size (le_max_right ..)))
    (rpow_nonneg (zero_le_one.trans h₂) _) (mul_nonneg h₆ (sq_nonneg _)))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
