module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two parameter paths may have completely different higher derivatives.
Compare their readings using only their value and tangent at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Filter Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile (gain codim)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Transport
open Source.Expansion (affine)
open Source.Insertion (Curve Tangent driveTest drive drift)
open QFTInfra.Foundation (Point)
open scoped Topology

variable {F : Frame} {a : Velocity} {ω b W f g : Point 2 → ℝ}
    {u v p q : ℝ → Point 2 → ℝ}

variable {Y Z U V : ℝ → Observable} {h k l m : ℝ → ℝ}
    {r s L d : ℝ} {z : Site} {i : Fin 3}

structure Contact (h k : ℝ → ℝ) : Prop where
  same : h 0 = k 0
  slope : ∃ d, HasDerivAt h d 0 ∧ HasDerivAt k d 0

namespace Contact

theorem sub (a : Contact h k) (b : Contact l m) :
    Contact (fun t => h t - l t) (fun t => k t - m t) := by
  obtain ⟨_,h₁,h₂⟩ := a.slope
  obtain ⟨_,h₃,h₄⟩ := b.slope
  exact ⟨congrArg₂ (· - ·) a.same b.same,_,h₁.sub h₃,h₂.sub h₄⟩

theorem add (a : Contact h k) (b : Contact l m) :
    Contact (fun t => h t + l t) (fun t => k t + m t) := by
  obtain ⟨_,h₁,h₂⟩ := a.slope
  obtain ⟨_,h₃,h₄⟩ := b.slope
  exact ⟨congrArg₂ (· + ·) a.same b.same,_,h₁.add h₃,h₂.add h₄⟩

theorem mul (a : Contact h k) (b : Contact l m) :
    Contact (fun t => h t * l t) (fun t => k t * m t) := by
  obtain ⟨_,h₁,h₂⟩ := a.slope
  obtain ⟨_,h₃,h₄⟩ := b.slope
  exact ⟨congrArg₂ (· * ·) a.same b.same,_,h₁.mul h₃,(h₂.mul h₄).congr_deriv
    (by simp only [a.same,b.same])⟩

theorem scale (a : Contact h k) (c : ℝ) :
    Contact (fun t => c*h t) (fun t => c*k t) := by
  obtain ⟨_,h₁,h₂⟩ := a.slope
  exact ⟨congrArg (c*·) a.same,_,h₁.const_mul c,h₂.const_mul c⟩

theorem sum {T : Finset Site} {f g : Site → ℝ → ℝ}
    (a : ∀ z ∈ T, Contact (f z) (g z)) :
    Contact (fun t => ∑ z ∈ T, f z t) (fun t => ∑ z ∈ T, g z t) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨rfl,_,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | @insert z T hz ih =>
    simp only [Finset.sum_insert hz]
    exact (a z (Finset.mem_insert_self ..)).add
      (ih fun w hw => a w (Finset.mem_insert_of_mem hw))

end Contact

def Match (Y Z : ℝ → Observable) :=
  ∃ U V, Tangent Y U ∧ Tangent Z V ∧ Y 0 = Z 0 ∧ U 0 = V 0

theorem Match.mul (a : Match Y Z) (b : Match U V) :
    Match (fun t => Y t * U t) (fun t => Z t * V t) := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := a
  obtain ⟨_,_,h₅,h₆,h₇,h₈⟩ := b
  exact ⟨_,_,h₁.mul h₅,h₂.mul h₆,by simp only [h₃,h₇],by simp only [h₃,h₄,h₇,h₈]⟩

theorem Match.sub (a : Match Y Z) (b : Match U V) :
    Match (fun t => Y t - U t) (fun t => Z t - V t) := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := a
  obtain ⟨_,_,h₅,h₆,h₇,h₈⟩ := b
  exact ⟨_,_,h₁.sub h₅,h₂.sub h₆,by simp only [h₃,h₇],by simp only [h₄,h₈]⟩

theorem Match.neg (a : Match Y Z) :
    Match (fun t => -Y t) (fun t => -Z t) := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := a
  exact ⟨_,_,h₁.neg,h₂.neg,by simp only [h₃],by simp only [h₄]⟩

theorem Match.field (hρ : 0 < F.ρ) (h : Curve u v) (h' : Curve p q)
    (he : u 0 = p 0) (hd : v 0 = q 0) :
    Match (fun t => F.field (u t)) (fun t => F.field (p t)) :=
  ⟨_,_,h.field hρ,h'.field hρ,by simp only [he],by simp only [hd]⟩

theorem Match.mean (a : Match Y Z) (hρ : 0 < F.ρ) (h : Curve u v) (h' : Curve p q)
    (he : u 0 = p 0) (hd : v 0 = q 0) :
    Contact (fun t => F.mean (u t) (Y t)) (fun t => F.mean (p t) (Z t)) := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := a
  exact ⟨by simp only [he,h₃],_,Source.Insertion.mean_derivative hρ h h₁,
    (Source.Insertion.mean_derivative hρ h' h₂).congr_deriv (by simp only [he,hd,h₃,h₄])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
