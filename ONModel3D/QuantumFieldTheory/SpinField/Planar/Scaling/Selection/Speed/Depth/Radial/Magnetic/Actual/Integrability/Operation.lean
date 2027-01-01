module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Strong
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the loss fixed as the desired precision grows. Each
positive degree of the posterior pays a fixed number of powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Filter Finset Reference
open Meet.Green (discount discount_pos)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {l : Filter ℕ} {N R S : ℕ → ℕ}
    {p q : ℕ → ℕ → Letters A} {V W : Rows A X S}

open MeasureTheory NonGaussian
open Meet.Reading (positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update.Ring (Physical Step)
open Jet (Panel Tame following)

local notation "Ω" => SpinConfiguration 2

variable [Nonempty A] {m : ℕ} {K : Channel (width m) A}
    {ν : ProbabilityMeasure Ω} {η κ : ℝ} {hc : Meet.Mixing.Interior K} {n : ℕ}
    {U : Panel A X S}

theorem Strong.read (h : Strong l R (fun s => 2*R s) q V) (g : Tame l R p q U)
    (hr : Physical ν η) (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (p s i) (q s i) η)
    (hp : ∀ s i S x, 0 < entries (p s i) S x) (hq : ∀ s i S x, 0 < entries (q s i) S x)
    (n : ℕ) :
    Strong l R (fun s => 2*R s) p
      (fun s x i => Update.Dual.reading hc (hp s i) n (U s x i).1 (V s x i)) := by
  obtain ⟨_,_,_,g⟩ := g
  obtain ⟨u,h⟩ := h
  refine ⟨u+n+2,fun t => ?_⟩
  obtain ⟨k,d,hk,h⟩ := h (t+1)
  have hi := (Update.Ring.input_two n (by omega : 0 < k)).trans (Update.Ring.input_le _ _)
  obtain ⟨δ,hδ,g⟩ := g (max 2 (field_order n k t u)) (le_max_left _ _)
  obtain ⟨C,hC,hc'⟩ := reading_price hr m n k d t u hk hδ
  refine ⟨Update.Ring.input n k,d+3*n,hi,fun γ hγ => ?_⟩
  obtain ⟨B,hB,g⟩ := g (γ/((n+1:ℕ):ℝ)) (by positivity)
  obtain ⟨D,hD,h⟩ := h (γ/((n+1:ℕ):ℝ)) (by positivity)
  refine ⟨C*D*B^n,by positivity,?_⟩
  filter_upwards [h,g,ht] with s hs gs ht x hx i hi
  have hw := discount_pos (γ/((n+1:ℕ):ℝ)) ((i:ℤ)-R s)
  have hu := hc' hc (hp s i) (hq s i) (ht i hi) (mul_pos hB hw) (mul_pos hD hw).le
    ((gs x hx i hi).field.mono (le_max_right _ _) le_rfl le_rfl) (hs x hx i hi)
  refine hu.mono (by positivity) le_rfl le_rfl le_rfl (le_of_eq ?_)
  conv_rhs => rw [← Jet.discount_power (Nat.succ_pos n) γ]
  rw [Nat.succ_eq_add_one,pow_succ,mul_pow]
  ring

theorem Strong.update (h : Strong l R (fun s => 2*R s) q (fun s x i => (U s x i).2))
    (g : Tame l R p q U)
    (hr : Physical ν η) (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (p s i) (q s i) η)
    (hp : ∀ s i S x, 0 < entries (p s i) S x) (hq : ∀ s i S x, 0 < entries (q s i) S x)
    (n : ℕ) :
    Strong l R (fun s => 2*R s) p
      (fun s x i => (Update.Power.update hc (hp s i) (hq s i) (S s) n (U s x i)).2) :=
  (h.read g hr ht hp hq n).add ((Strong.average hq).read g hr ht hp hq (n+1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
