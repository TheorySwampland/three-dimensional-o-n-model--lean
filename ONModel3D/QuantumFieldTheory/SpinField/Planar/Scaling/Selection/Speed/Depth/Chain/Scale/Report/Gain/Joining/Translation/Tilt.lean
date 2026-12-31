module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Scan
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring

/-! The original partition normalizes all deletions of the finite positive tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset hiding expect

structure Tilt (A : Type) [MeasurableSpace A] where
  base : Letters A
  zone : Finset Site
  u : Site → A → ℂ → ℂ
  off : ∀ x ∉ zone, ∀ a z, u x a z = 0
  zero : ∀ x a, u x a 0 = 0
  analytic : ∀ x a, AnalyticAt ℂ (u x a) 0
  real : ∀ x a, RealNear (u x a)

namespace Tilt

variable {A : Type} [MeasurableSpace A] (t : Tilt A) (S : Finset Site)

def raw (w : Site → A) (z : ℂ) := ∏ x ∈ t.zone \ S, (1 + t.u x (w x) z)

def partition : ℂ → ℂ := scan t.base (t.raw ∅)

def pay (w : Site → A) (z : ℂ) := t.raw S w z / t.partition z

theorem raw_support : DependsOn (t.raw S) (↑(t.zone \ S) : Set Site) := by
  intro w w' h
  funext z
  exact prod_congr rfl fun x hx => by rw [h x hx]

theorem pay_support : DependsOn (t.pay S) (↑(t.zone \ S) : Set Site) := by
  intro w w' h
  funext z
  rw [pay,pay,t.raw_support S h]

theorem partition_zero : t.partition 0 = 1 := by
  simp [partition,scan,raw,t.zero]

theorem raw_analytic (w : Site → A) : AnalyticAt ℂ (t.raw S w) 0 :=
  Finset.analyticAt_fun_prod _ fun x _ => analyticAt_const.add (t.analytic x _)

theorem raw_insert (x : Site) (hx : x ∉ S) (w : Site → A) (z : ℂ) :
    t.raw S w z = (1 + t.u x (w x) z) * t.raw (insert x S) w z := by
  by_cases hi : x ∈ t.zone
  · have he : t.zone \ S = insert x (t.zone \ insert x S) := by
      ext y
      by_cases hy : y = x <;> simp [hy,hi,hx]
    rw [raw,he,prod_insert (by simp)]
    rfl
  · have he : t.zone \ S = t.zone \ insert x S := by
      ext y
      by_cases hy : y = x <;> simp [hy,hi]
    rw [raw,he,t.off x hi,add_zero,one_mul]
    rfl

theorem pay_insert (x : Site) (hx : x ∉ S) (w : Site → A) :
    t.pay S w = t.pay (insert x S) w + t.pay (insert x S) w * t.u x (w x) := by
  funext z
  simp only [Pi.add_apply,Pi.mul_apply,pay,t.raw_insert S x hx]
  ring

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

theorem partition_analytic : AnalyticAt ℂ t.partition 0 :=
  scan_analytic _ (t.raw_support ∅) (t.raw_analytic ∅)

theorem pay_analytic (w : Site → A) : AnalyticAt ℂ (t.pay S w) 0 :=
  (t.raw_analytic S w).div t.partition_analytic (by rw [t.partition_zero]; exact one_ne_zero)

def mean (f : Test A) := scan t.base fun w z => (f w : ℂ) * t.pay S w z

theorem jet_mean {f : Test A} {V : Finset Site} (hf : Reads V f) (k : ℕ) :
    jet (t.mean S f) k = expect t.base (fun w => f w * jet (t.pay S w) k) := by
  have hs : DependsOn (fun w z => (f w:ℂ) * t.pay S w z) (↑(V ∪ (t.zone \ S)) : Set Site) := by
    intro w w' h
    have h₁ := hf.support (fun i hi => h i (mem_union_left _ hi))
    have h₂ := t.pay_support S (fun i hi => h i (mem_union_right _ hi))
    dsimp only
    rw [h₁,h₂]
  rw [mean,scan_jet _ hs (fun w => analyticAt_const.mul (t.pay_analytic S w))]
  simp only [jet_const]

end Tilt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
