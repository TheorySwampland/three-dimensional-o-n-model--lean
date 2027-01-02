module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Guard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the central sum and the extensive energy in the new law, paying just one polynomial cost on the panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds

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

open Chain.Scale.Report.Gain.Carrier (sharpen sharp_translate translated_mean
  energy_change sharp_sum_prod word_moment)
open Chain.Scale.Report.Gain.Interior (sharp sharp_change)
open Reverse (Test normAt)
open Update (central)
open StatisticalMechanics

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {y : ℝ} {a J : ℕ}
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)

open Actual.Whitney.Dual (gate)

def price (m N s : ℕ) : ℝ :=
  8*(1+(N:ℝ))^4 + (box m).card*((s+1:ℕ):ℝ)

theorem change {C : ℝ} (hq : ∀ S x, 0 < entries q S x)
    (hk : 0 < k) (hy : 0 ≤ y)
    {F G : Test A N}
    (he : (table q hq (box N)).mean (fun x => |sharp p q (box N) F x-G x|^k) ≤
      C^k*((4*3^(d*k))*((1+(N:ℝ))^a*y)^(d*k)))
    (hC : 0 ≤ C) :
    Moment (table q hq (box N)) k (C*(4*3^(d*k))*((1+(N:ℝ))^a*y)^d) (gate p q N F-G) := by
  have hb : (1:ℝ) ≤ 4*3^(d*k) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨by positivity,he.trans ?_⟩
  rw [mul_pow (C * _),mul_pow C,← pow_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_self_pow₀ hb hk.ne') (by positivity)) (by positivity)

include hp hq in
theorem both (hP : Homogeneous p) (hQ : Homogeneous q)
    (hδ : 0 < δ) (hf : Decays p (2*k) δ 1 H) (hk : 0 < k) (hd : 0 < d)
    (h : Chain.Scale.Report.distance (2*(d*k)) a p q ≤ y) (m s : ℕ) :
    let N := combine s m
    let M := price m N s * (4*3^(d*k)) * ((1+(N:ℝ))^a*y)^d
    Moment (table q hq (box N)) k M
      (gate p q N (central m s H) - central m s (sharpen p q H)) ∧
    Moment (table q hq (box N)) k M
      (gate p q N (energy H N) - energy (sharpen p q H) N) := by
  have hy := (Chain.Scale.Report.distance_nonneg ..).trans h
  have h₁ := central_change hp hq hP hQ hδ hf hk (Nat.mul_pos hd hk) h m s
  have h₂ := energy_change hP hQ hp hq hδ hf hk (Nat.mul_pos hd hk) h (combine s m)
  rw [one_pow,mul_one] at h₂
  dsimp only
  constructor
  · refine (change hq hk hy h₁ (by positivity)).mono ?_
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  refine (change hq hk hy h₂ (by positivity)).mono ?_
  gcongr
  exact le_add_of_nonneg_right (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds
end
