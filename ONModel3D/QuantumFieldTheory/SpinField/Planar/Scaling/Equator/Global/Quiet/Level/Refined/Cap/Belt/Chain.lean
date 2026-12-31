module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Opposite
import Mathlib.Tactic.Linarith

/-! Move the exterior of the chart into the outer end of the
measurement. The only ordinary informations subtracted are between
the nested disks and exteriors at positive distance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt

open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Parity (delta Opposite direct)
open Refined.Form (Triple)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {x Ω : H} {I X Y V B : VonNeumannAlgebra H}

private theorem second (hx : ‖x‖ = 1) (a : Triple I X V) (b : Triple I X B)
    (h : Apart B V) (hf : FiniteInfo x (join B V) (join I X)) :
    (delta x (join I B) V X).toReal =
      mutualInfo x (join B V) (join I X) - mutualInfo x (join B V) I -
        (mutualInfo x B (join I X) - mutualInfo x B I) := by
  have : Nontrivial H := ⟨x,0,fun he => by simp [he] at hx⟩
  have c : Triple I X (join B V) :=
    ⟨a.base,a.left,b.right.join_of_apart a.right h,a.px,b.py.join_right a.py,
      b.xy.join_right a.xy⟩
  have hs : delta x I (join B V) X = delta x I B X + delta x (join I B) V X :=
    a.base.arm_split hx a.left b.right a.right a.px b.py a.py b.xy a.xy h
  have hn : delta x I (join B V) X ≠ ⊤ := by
    rw [delta,hf.charge_eq hx c.base c.right c.left c.px c.apart,change]
    exact ENNReal.ofReal_ne_top
  rw [hs] at hn
  obtain ⟨h₁,h₂⟩ := ENNReal.add_ne_top.mp hn
  have he := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_add h₁ h₂,direct hx c hf,direct hx b (hf.mono hx (le_join_left ..) le_rfl)] at he
  linarith only [he]

theorem chain (v : Vacuum Ω) (hx : ‖x‖ = 1)
    (hi : (spatialGain Ω).test I) (hv : (spatialGain Ω).test V)
    (a : Triple I X V) (b : Triple I X B)
    (c : Triple X (join Y V) I) (d : Triple B (join Y V) I) (e : Triple Y X V)
    (h : Apart B V) (o : Opposite X B I (join Y V)) (q : Opposite (join I B) Y V X)
    (hf : FiniteInfo x I (join B (join Y V)))
    (hg : FiniteInfo x (join B V) (join I X)) :
    (delta x X I (join Y V)).toReal + (delta x Y V X).toReal +
        mutualInfo x B (join I X) =
      mutualInfo x I (join B (join Y V)) +
        mutualInfo x (join B V) (join I X) - mutualInfo x (join B V) I := by
  have : Nontrivial H := ⟨x,0,fun he => by simp [he] at hx⟩
  have f : Triple (join I B) X V :=
    ⟨a.base.join_of_apart b.right b.py,a.left,a.right,a.px.join_left b.xy.symm,
      a.py.join_left h,a.xy⟩
  rw [o.eq v hx hi c d,direct hx d hf,← q.eq v hx hv f e,second hx a b h hg,
    mutual_swap hx b.py]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt
