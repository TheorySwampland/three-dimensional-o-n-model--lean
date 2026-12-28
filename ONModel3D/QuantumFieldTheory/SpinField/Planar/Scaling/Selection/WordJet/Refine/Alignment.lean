module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Calibrate a parent prediction and a child prediction against the
same physical two-point distance. Both the rounded child reference and
the rounded child leg may have different residues. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine

open Finset PowerSeries

variable {Ω I : Type*} {s : Finset Ω} {q : Ω → ℝ}
    {k : ℕ} {r K δ : ℝ}

/-- F encodes the child forecasts at the different rounding residues.
G is the parent forecast, and p is the density of the common reference
functional. U and V are the two individual reference roots. The
diagonal child pair Y includes the squared parent pairing. -/
theorem calibrated_fourth (hq : ∀ x ∈ s, 0 ≤ q x) (hm : ∑ x ∈ s, q x ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (F : I → Ω → Direction) (G p ρ : Ω → Direction) (U V : Direction)
    (Y : I → Direction) (o d i : I) (X Z : Ω → Direction)
    (hu : testNorm k r (1-U) ≤ 1/8) (hv : testNorm k r (1-V) ≤ 1/8)
    (hb : testNorm k r (1-pair s q p G) ≤ 1/8)
    (ha : ∀ j, testNorm k r (1-pair s q p (F j)) ≤ 1/8)
    (hs : ∀ j, testNorm k r ((U*pair s q p (F j)) * (U*pair s q p (F j)) - Y j) ≤ δ)
    (ht : ∀ j, testNorm k r (Y j - Y o) ≤ δ)
    (hcross : testNorm k r ((V*pair s q p G) * (V*pair s q p G) -
      (U*pair s q p (F o)) * (U*pair s q p (F d))) ≤ δ)
    (hp : ∑ x ∈ s, q x * testNorm k r (p x)^2 ≤ K^2)
    (hρ : ∑ x ∈ s, q x * testNorm k r (ρ x)^8 ≤ K^8)
    (hg : ∑ x ∈ s, q x * testNorm k r (G x)^8 ≤ K^8)
    (he : ∑ x ∈ s, q x * (∑ y ∈ s, q y * testNorm k r (wedge (F i) G x y)^8) ≤ δ^8)
    (hx : ∀ x ∈ s, V * X x = F i x) (hz : ∀ x ∈ s, U * Z x = G x) :
    ∑ x ∈ s, q x * testNorm k 1 (ρ x * (X x-Z x))^4 ≤ (192 * (r⁻¹)^k * K^2 * δ)^4 := by
  have hN := (test_one k r).le
  have hc := calibrate (F := fun j => U * pair s q p (F j)) hN (test_double k r) o d
    (fun j => close_product hN hu (ha j)) (close_product hN hv hb) hs ht hcross i
  have h₁ := wedge_bound hq hm hp he
  have h₂ := eighth (D := fun x => X x - Z x) hq (by norm_num : (0:ℝ) ≤ 16)
    (by positivity : (0:ℝ) ≤ 8 * (10 * δ)) (mul_nonneg hK hδ) hK h₁ hg
    (fun x h => calibrated_error hN (hu.trans (by norm_num)) (hv.trans (by norm_num))
      (hb.trans (by norm_num)) hc (hx x h) (hz x h))
  exact (density_fourth hq hr hr' hρ h₂).trans_eq (by congr 1; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine
