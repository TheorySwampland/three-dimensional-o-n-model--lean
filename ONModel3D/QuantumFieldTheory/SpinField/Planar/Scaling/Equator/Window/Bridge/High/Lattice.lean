module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High.Reveal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Lattice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scale a copy of the channel to pay the constant of the chosen
moment. Its original spatial budget then bounds the larger sum of
costs on every subcube simultaneously. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Window.Prediction
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord)
open Thermal.Dose (arm)

variable {Λ : Finset Site} {β C ν : ℝ} {G : ℕ → ℝ} {R n : ℕ} {x : ↥Λ}
    {ι : Type} [Fintype ι]

theorem cost_scale (A : Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)
    (G : ℕ → ℝ) (t : ℝ) (y : ↥Λ) (r : ℕ) (k : ι) :
    (frame (A.scale t) D ξ).cost G y r k = t^2 * (frame A D ξ).cost G y r k := by
  let d := gap y.val (A.atSite k).val
  change (if d ≤ r/2 then (t*A.amp k * G (d/4)^2/G r)^2 else 0) =
    t^2 * (if d ≤ r/2 then (A.amp k * G (d/4)^2/G r)^2 else 0)
  split <;> ring

theorem ready (hn : 0 < n) (he : Even n) (hβ : β ∈ Set.Icc 0 betaChi)
    (h : Profile G C ν) (ha : ∀ t : ℕ, arm betaChi (box t) 0 ≤ G t)
    (A : Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)
    (hx : move x.val (box (R+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box R))
    (hA : ∀ k, 0 ≤ A.amp k)
    (hs : ∀ i, (1+tariff n) * A.price i ≤ Profile.precision G C ν R) :
    Ready n (frame A D ξ) (hidden (freeGraph hβ.1 Λ) D ξ).toMeasure G (4*C) x R := by
  have ht := tariff_nonneg n
  have hs' (i) : A.price i ≤ Profile.precision G C ν R :=
    (le_mul_of_one_le_left (A.price_nonneg i) (le_add_of_nonneg_right ht)).trans (hs i)
  refine ⟨budget hβ h ha A D ξ hx hD hA hs',hn,he,?_⟩
  let t := Real.sqrt (1+tariff n)
  have ht' : t^2 = 1+tariff n := Real.sq_sqrt (by positivity)
  have hw (i) : (A.scale t).price i ≤ Profile.precision G C ν R := by
    rw [Channel.price_scale,ht']
    exact hs i
  have hb := budget hβ h ha (A.scale t) D ξ hx hD
    (fun k => mul_nonneg (Real.sqrt_nonneg _) (hA k)) hw
  intro y r hr
  have hh := hb.charge y r hr
  simp only [cost_scale,← Finset.mul_sum,ht'] at hh
  have hf : 0 ≤ ∑ k, (frame A D ξ).cost G y r k :=
    Finset.sum_nonneg fun _ _ => Frame.cost_nonneg ..
  refine le_trans ?_ hh
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hf
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right price_nonneg))

theorem single (hn : 0 < n) (he : Even n) (hβ : β ∈ Set.Icc 0 betaChi)
    (h : Profile G C ν) (ha : ∀ t : ℕ, arm betaChi (box t) 0 ≤ G t)
    (A : Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)
    (hx : move x.val (box (R+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box R))
    (hA : ∀ k, 0 ≤ A.amp k)
    (hs : ∀ i, (1+tariff n) * A.price i ≤ Profile.precision G C ν R) (i : Fin 2) :
    moment (hidden (freeGraph hβ.1 Λ) D ξ).toMeasure (A.input D ξ)
      (fun η => coord i x (splice D η ξ)) n ≤ (4*C * G R)^n := by
  have hh := (ready hn he hβ h ha A D ξ hx hD hA hs).single Finset.univ i
  rw [table_eq] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High
