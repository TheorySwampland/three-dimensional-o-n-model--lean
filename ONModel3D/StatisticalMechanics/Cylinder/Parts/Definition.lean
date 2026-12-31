module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Combine
import Mathlib.Tactic

/-! A quadratic form may have a different rotation and residual from
the extensive squared mean. The visible load, geometry, action and
probability measure are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts

open Finset MeasureTheory Conditional.Form
open FixedCenter.Large.Sign (Blind)
open LayerBridge.Capacity (Changes)
open Sign (action axis)
open Blocks (load block derivative project flux bond integrable_on)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {β h K : ℝ} {p : Site →+ T} {c : Fin N} {d : T → T → ℝ} {w : T → ℝ}
    {f C : (T → Spin N) → T → ℝ} {D : (T → Spin N) → T → T → ℝ}

def torque (d : T → T → ℝ) (w : T → ℝ) (c : Fin N) (B : Finset T) (σ : T → Spin N) :=
  ∑ i ∈ B, G d w c i σ

def boundary (β : ℝ) (p : Site →+ T) (h : ℝ) (d : T → T → ℝ) (w : T → ℝ)
    (c : Fin N) (B : Finset T) (σ : T → Spin N) :=
  ∑ i ∈ B, flux β p (A d w β p h) c i σ

def diagonal (β : ℝ) (p : Site →+ T) (h : ℝ) (d : T → T → ℝ) (w : T → ℝ)
    (D : (T → Spin N) → T → T → ℝ) (B : Finset T) (i : T) (σ : T → Spin N) :=
  project (action β p h) (residual d w β p h) σ (derivative D B i)

def correction (β : ℝ) (p : Site →+ T) (h : ℝ) (d : T → T → ℝ) (w : T → ℝ)
    (D : (T → Spin N) → T → T → ℝ) (B : Finset T) (σ : T → Spin N) :=
  ∑ i ∈ B, diagonal β p h d w D B i σ

structure Input (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N)
    (d : T → T → ℝ) (w : T → ℝ) (f C : (T → Spin N) → T → ℝ)
    (D : (T → Spin N) → T → T → ℝ) (K : ℝ) : Prop where
  continuous_U : Continuous (value (N := N) d w)
  continuous_G : ∀ i, Continuous (G d w c i)
  changes_U : ∀ i, Changes 0 c (Pi.single i 1) (value d w) (G d w c i)
  continuous_f : ∀ i, Continuous (fun σ => f σ i)
  blind_f : ∀ i, Blind (0 : Fin N) (fun σ => f σ i)
  continuous_D : ∀ i j, Continuous (fun σ => D σ i j)
  changes_F : ∀ i, Changes 0 c (Pi.single i 1) (F d w β p h)
    (fun σ => axis σ i * f σ i)
  changes_load : ∀ i j, Changes 0 c (Pi.single i 1)
    (fun σ => load β p h f σ j) (fun σ => D σ i j)
  cond : ∀ σ i j, Sign.expectation (action β p h)
    (fun s => residual d w β p h s * D s i j) σ = C σ i * D σ i j
  integrable_C : ∀ i, Integrable (fun σ => C σ i ^ 4) (Ghost.law N β p h)
  fourth_C : ∀ i, (∫ σ, C σ i ^ 4 ∂Ghost.law N β p h) ≤ K
  fourth_cov : ∀ i, (∫ σ, A d w β p h σ i ^ 4 ∂Ghost.law N β p h) ≤ K
  fourth_f : ∀ i, (∫ σ, f σ i ^ 4 ∂Ghost.law N β p h) ≤ K
  fourth_D : ∀ i, (∫ σ, (∑ j, |D σ i j|) ^ 4 ∂Ghost.law N β p h) ≤ K

omit [AddCommGroup T] [DecidableEq T] in
theorem torque_univ (c : Fin N) (hd : ∀ i j, d i j = d j i) :
    torque d 0 c Finset.univ = 0 := by
  funext σ
  simp only [torque,G,Pi.zero_apply,zero_mul,sub_zero]
  let g (i j : T) := 2 * d i j * bond axis c i j σ
  have he : (∑ i, ∑ j, g i j) = -(∑ i, ∑ j, g i j) := by
    conv => lhs; rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold g bond
    rw [hd i j]
    ring
  change (∑ i, ∑ j, g i j) = 0
  linarith only [he]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts
end
