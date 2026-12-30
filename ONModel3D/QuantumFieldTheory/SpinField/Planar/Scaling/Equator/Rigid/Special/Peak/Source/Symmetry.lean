module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Pairing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The spherical reflection interchanging the two marked points
changes the sign of the nonconstant direction. Its derivative
therefore vanishes before the second point is integrated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open scoped Topology

open Equator.Quiet.Sphere (turn turn_origin turn_ne turn_twice)
open scoped ContDiff

abbrev PairField := Point 2 → (Point 2 → ℝ) → ℝ

def constantKernel (F : PairField) (T : ℝ) (z : Point 2) : ℝ := F z (fun _ => T)

def twistSource (d T ρ : ℝ) (z : Point 2) (w : ℝ × ℝ) (q : Point 2) : ℝ :=
  T * exp (-d * (w.2 + w.1 * (chordLog ρ 0 q - chordLog ρ z q)))

def twisted (F : PairField) (d T ρ : ℝ) (z : Point 2) (w : ℝ × ℝ) : ℝ :=
  F z (twistSource d T ρ z w)

/-- Smoothness is needed only on the plane of the constant and
antisymmetric perturbations. The pole of the chart is excluded from
the equality of the two positive sources. -/
structure Reflects (F : PairField) (d : ℝ) : Prop where
  plane : ∀ T > 0, ∀ ρ > 0, ∀ z ≠ 0, DifferentiableAt ℝ (twisted F d T ρ z) 0
  exchange : ∀ z ≠ 0, ∀ a ≠ 0, turn a 0 = z → ∀ f g : Point 2 → ℝ,
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → (∀ q, 0 < f q) → (∀ q, 0 < g q) →
    (∀ q ≠ a, f (turn a q) = g q) → F z f = F z g

variable {F : PairField} {d T ρ : ℝ} {z : Point 2}

theorem twist_smooth (d T : ℝ) (hρ : 0 < ρ) (z : Point 2) (w : ℝ × ℝ) :
    ContDiff ℝ ∞ (twistSource d T ρ z w) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_const.add
    (contDiff_const.mul ((chordLog_smooth hρ 0).sub (chordLog_smooth hρ z))))).exp

theorem Reflects.even (h : Reflects F d) (hT : 0 < T) (hρ : 0 < ρ) (hz : z ≠ 0) (t : ℝ) :
    twisted F d T ρ z (t, 0) = twisted F d T ρ z (-t, 0) := by
  obtain ⟨a, ha, he⟩ := turn_origin hz
  have hz' : z ≠ a := he ▸ turn_ne (Ne.symm ha)
  have h₀ : turn a z = 0 := by rw [← he, turn_twice]
  refine h.exchange z hz a ha he _ _ (twist_smooth _ _ hρ _ _) (twist_smooth _ _ hρ _ _)
    (fun _ => mul_pos hT (exp_pos _)) (fun _ => mul_pos hT (exp_pos _)) ?_
  intro q hq
  have hp := chordLog_turn ρ (Ne.symm ha) hq
  have hq' := chordLog_turn ρ hz' hq
  rw [he] at hp
  rw [h₀] at hq'
  simp only [twistSource, hp, hq', neg_mul, ← mul_neg, neg_sub]

private theorem tilted_derivative {f : ℝ × ℝ → ℝ} {b : ℝ}
    (hf : DifferentiableAt ℝ f 0) (he : ∀ t, f (t, 0) = f (-t, 0))
    (h₀ : HasDerivAt (fun t => f (0, t)) b 0) (a : ℝ) :
    HasDerivAt (fun t => f (t, t * a)) (a * b) 0 := by
  let D := fderiv ℝ f 0
  have line (v : ℝ × ℝ) : HasDerivAt (fun t : ℝ => f (t • v)) (D v) 0 := by
    have hd : HasFDerivAt f D ((0 : ℝ) • v) := by rw [zero_smul]; exact hf.hasFDerivAt
    simpa only [one_smul, Function.comp_def] using
      hd.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  have h₁ : HasDerivAt (fun t => f (t, 0)) (D (1, 0)) 0 := by
    simpa [Prod.smul_mk] using line (1, 0)
  have h₂ : HasDerivAt (fun t => f (t, 0)) (-D (1, 0)) 0 := by
    have ht : HasDerivAt (fun t => f (-t, 0)) (-D (1, 0)) 0 := by
      have hn := line (-(1, 0))
      rw [map_neg] at hn
      simpa [Prod.smul_mk] using hn
    exact ht.congr_of_eventuallyEq (Eventually.of_forall he)
  have h₃ : HasDerivAt (fun t => f (0, t)) (D (0, 1)) 0 := by
    simpa [Prod.smul_mk] using line (0, 1)
  have hz : D (1, 0) = 0 := by linarith only [h₁.unique h₂]
  have hp : D (1, a) = a * b := by
    rw [show ((1, a) : ℝ × ℝ) = (1, 0) + a • ((0, 1) : ℝ × ℝ) by ext <;> simp,
      map_add, map_smul, hz, h₃.unique h₀, zero_add, smul_eq_mul]
  simpa [Prod.smul_mk, hp] using line (1, a)

def exchanged (F : PairField) (d T ρ : ℝ) (z : Point 2) : ℝ :=
  deriv (fun t => twisted F d T ρ z (t, t * chordLog ρ 0 z)) 0

theorem Reflects.exchanged_eq {D : ℝ → Point 2 → ℝ} {U : ℝ}
    (h : Reflects F d) (hp : SphericalPair (constantKernel F) D d U)
    (hT : 0 < T) (hρ : 0 < ρ) (hz : z ≠ 0) :
    exchanged F d T ρ z = -d * T * (chordLog ρ 0 z * D T z) := by
  have h₀ : HasDerivAt (fun t => twisted F d T ρ z (0, t)) (-d * T * D T z) 0 := by
    have hq : HasDerivAt (fun t => T * exp (-d * t)) (T * -d) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (-d)).exp.const_mul T)
    have ht : HasDerivAt (fun u => constantKernel F u z) (D T z) (T * exp (-d * 0)) := by
      simpa using hp.derivative T hT z hz
    have hi := ht.comp 0 hq
    rw [show D T z * (T * -d) = -d * T * D T z by ring] at hi
    have he (t : ℝ) : twistSource d T ρ z (0, t) = fun _ => T * exp (-d * t) := by
      funext q
      simp [twistSource]
    simpa only [Function.comp_def, twisted, he, constantKernel] using hi
  rw [exchanged, (tilted_derivative (h.plane _ hT _ hρ _ hz) (h.even hT hρ hz) h₀ _).deriv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end
