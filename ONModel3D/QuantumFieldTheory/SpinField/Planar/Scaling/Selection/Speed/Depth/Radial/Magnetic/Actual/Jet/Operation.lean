module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Tame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subexponential price is preserved under each homogeneous
operation. Choose the tilt of the input after the degree is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Filter Finset Reference MeasureTheory NonGaussian
open Meet.Green (discount discount_pos)
open Meet.Reading (positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update.Power (Pair Bound demand output update extract)
open Update.Ring (Physical Step)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

theorem discount_power {d : ℕ} (hd : 0 < d) (γ : ℝ) (i : ℤ) :
    discount (γ/d) i ^ d = discount γ i := by
  rw [discount,discount,← Real.exp_natCast_mul]
  exact congrArg Real.exp (by have h₀ : 0 < (d:ℝ) := Nat.cast_pos.mpr hd; field_simp)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {l : Filter ℕ} {R S : ℕ → ℕ}
    {p q : ℕ → ℕ → Letters A} {V : Panel A X S}
    {m : ℕ} {K : Channel (width m) A} {ν : ProbabilityMeasure Ω} {η κ : ℝ}
    {hc : Meet.Mixing.Interior K} {n d : ℕ}

theorem Tame.operation (h : Tame l R p q V)
    (hr : Physical ν η) (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (p s i) (q s i) η)
    (hp : ∀ s i S x, 0 < entries (p s i) S x) (hq : ∀ s i S x, 0 < entries (q s i) S x)
    (hd : 0 < d) :
    Tame l R q p (fun s x i => update hc (hp s i) (hq s i) (S s) d (V s x i)) := by
  obtain ⟨k,a,hk,h⟩ := h
  have hk' : 0 < k := by omega
  have ht' (j : ℕ) : 2 ≤ Update.Ring.input j k :=
    (Update.Ring.input_two j hk').trans (Update.Ring.input_le _ _)
  have ho : 2 ≤ output d k := (ht' d).trans (le_max_left _ _)
  refine ⟨output d k,a+3*(d+1),ho,fun J hJ => ?_⟩
  obtain ⟨δ,hδ,h⟩ := h (demand d J k) (ho.trans (le_max_right _ _))
  obtain ⟨c,hc',B,hB,hb⟩ := Update.Power.result hr m d J k a hd (by omega) hk' hδ
  refine ⟨c,hc',fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h (γ/((d+1:ℕ):ℝ)) (by positivity)
  refine ⟨B*C^(d+1),by positivity,?_⟩
  filter_upwards [h,ht] with s hs ht x hx i hi
  have hu := hb hc (hp s i) (hq s i) (ht i hi) (mul_pos hC (discount_pos _ _)) (hs x hx i hi)
  rwa [mul_pow,discount_power (Nat.succ_pos _),← mul_assoc] at hu

omit [Nonempty A] in
theorem Tame.coefficient {U : ℝ → Panel A X S}
    (h : ∀ t : ℝ, Tame l R p q (U t)) (n k : ℕ) :
    Tame l R p q (fun s x i => extract n k (fun t => U t s x i)) :=
  Tame.sum (J := range (n+1)) (U := fun j s x i => Update.Power.weight n k j • U j s x i)
    (fun j _ => (h j).scale _)

omit [Nonempty A] in
theorem Tame.curve {U : ℕ → Panel A X S} (h : ∀ j < n, Tame l R p q (U j)) (t : ℝ) :
    Tame l R p q (fun s x i => Jet.curve (fun j => U j s x i) n t) :=
  Tame.sum (J := univ) (U := fun (j : Fin n) s x i => t^(j.val+1) • U j.val s x i)
    (fun j _ => (h _ j.isLt).scale _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
