module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common.Side
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The bounded response of the first law is tested in both output laws. The second posterior uses the physical tilt and the same bounded perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

open Nest (law total response localValue)
open Update.Clip (order reach)
open WordJet (read)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p p' q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hp' : ∀ S x, 0 < entries p' S x} {hz : ∀ S x, 0 < entries z S x}
    {ε C y : ℝ} {I : ℕ} {h : s ≤ N}

omit [Nonempty A] in
theorem join (hk : 0 < k) (hy : 0 < y) (hy' : y ≤ 1)
    (hC : 0 < C) (hd : 2*(n+1) ≤ d)
    (hc₁ : cost d*y^(n+1) ≤ y^n)
    (hc₂ : 2*(C+cost d)*y^(n+1) ≤ y^n)
    (hs : Source hc hp hq hz h H d I (Real.sqrt y))
    (tilt : Finite.Tilt d k I C) (ht : K.push q = z)
    (hH : Moment (table q hq (box (combine N m))) I y (energy H (combine N m)))
    {B G : Word A (combine s m) → ℝ} (hB : ∀ x, |B x| ≤ y) (hG : ∀ x, |G x| ≤ 1)
    {F₁ F₂ : Word A s → ℝ}
    (h₁ : Moment (table p' hp' (box N)) k (cost d*y^(n+1))
      (outer hc hp h 0 d B G - F₁ ∘ extract h))
    (h₂ : Moment (table z hz (box N)) k (cost d*y^(n+1))
      (outer hc hq h H d B G - F₂ ∘ extract h)) :
    Holds hp' hz h k (Finite.limit d) (y^n) F₁ F₂ := by
  have hu := Real.sqrt_le_one.mpr hy'
  have hr : y ≤ Real.sqrt y := by
    exact (Real.sq_sqrt hy.le).symm.le.trans
      (pow_le_of_le_one (Real.sqrt_nonneg _) hu (by decide : (2:ℕ) ≠ 0))
  have hv : Real.sqrt y ^ d ≤ y^(n+1) := by
    refine (pow_le_pow_of_le_one (Real.sqrt_nonneg _) hu hd).trans_eq ?_
    rw [pow_mul,Real.sq_sqrt hy.le]
  have hw : Moment (table z hz (box N)) k (C*Real.sqrt y^d)
      (capped hc hp h d B G - outer hc hq h H d B G) :=
    hs.apply tilt ht (Real.sqrt_pos.mpr hy) hu (hH.mono hr) (fun x => (hB x).trans hr) hG
  rw [zero] at h₁
  refine ⟨capped hc hp h d B G,fun x => uniform (Nest.law hc hp N x) d (B := B ∘ extract (combine_mono m h)) (G := G ∘ extract (combine_mono m h)) (fun _ => (hB _).trans hy') (fun _ => hG _),
    h₁.mono hc₁,(triangle hk hw h₂).mono ?_⟩
  refine le_trans ?_ hc₂
  rw [mul_assoc (2:ℝ) (C + _),add_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hv hC.le) le_rfl) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common
end
