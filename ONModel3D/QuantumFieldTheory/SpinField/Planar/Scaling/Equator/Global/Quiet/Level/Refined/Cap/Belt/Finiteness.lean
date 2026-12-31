module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Actual.Ordinary
import Mathlib.Tactic.Linarith

/-! Only the ordinary information against the fixed chart exterior
is needed a priori. The two smaller gaps have finite information
by the corresponding separated conditional measurements. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt

open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Parity (delta Opposite)
open Refined.Form (Triple)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x Ω : H} {P Q I X Y V B : VonNeumannAlgebra H}

theorem promote (hx : ‖x‖ = 1) (ha : Approximable X) (hp : Apart X P) (hq : Apart X Q)
    (hf : FiniteInfo x P X) (hc : chargeAt x P Q X ≠ ⊤) : FiniteInfo x X Q := by
  have h : Strong.Ordinary x X Q ((chargeAt x P Q X).toReal + mutualInfo x P X) := by
    intro A hA hi
    have hm := hf.mutual_mono hx hi
    rw [mutual_swap hx (hp.mono hi le_rfl).symm] at hm
    have hd := change_le hA hi x P Q
    rw [change,ENNReal.ofReal_le_iff_le_toReal hc] at hd
    linarith only [hm,hd]
  exact (h.finite hx hq ha).1

variable [TopologicalSpace.SeparableSpace H]

theorem finite_chain (v : Vacuum Ω) (hx : ‖x‖ = 1)
    (hi : (spatialGain Ω).test I) (hv : (spatialGain Ω).test V)
    (a : Triple I X V) (b : Triple I X B)
    (c : Triple X (join Y V) I) (d : Triple B (join Y V) I) (e : Triple Y X V)
    (h : Apart B V) (o : Opposite X B I (join Y V)) (q : Opposite (join I B) Y V X)
    (hf : FiniteInfo x B (join I X))
    (h₁ : delta x X I (join Y V) ≠ ⊤) (h₂ : delta x Y V X ≠ ⊤) :
    FiniteInfo x I (join B (join Y V)) ∧ FiniteInfo x (join I X) (join B V) := by
  have : Nontrivial H := ⟨x,0,fun he => by simp [he] at hx⟩
  have f : Triple (join I B) X V :=
    ⟨a.base.join_of_apart b.right b.py,a.left,a.right,a.px.join_left b.xy.symm,
      a.py.join_left h,a.xy⟩
  rw [o.eq v hx hi c d] at h₁
  rw [← q.eq v hx hv f e] at h₂
  have hh := promote hx d.right d.py.symm d.apart.symm (hf.mono hx le_rfl (le_join_left ..)) h₁
  refine ⟨hh,?_⟩
  have hs : delta x I (join B V) X = delta x I B X + delta x (join I B) V X :=
    a.base.arm_split hx a.left b.right a.right a.px b.py a.py b.xy a.xy h
  have hb : delta x I B X ≠ ⊤ := by
    rw [delta,hf.charge_eq hx b.base b.right b.left b.px b.apart,change]
    exact ENNReal.ofReal_ne_top
  have hg : delta x I (join B V) X ≠ ⊤ := hs.symm ▸ ENNReal.add_ne_top.mpr ⟨hb,h₂⟩
  have ha := b.right.join_of_apart a.right h
  have hm := b.apart.join_right a.apart
  exact (promote hx ha (b.py.join_right a.py).symm hm.symm
    (hh.mono hx le_rfl (join_mono le_rfl (le_join_right ..))) hg).swap hx hm.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt
