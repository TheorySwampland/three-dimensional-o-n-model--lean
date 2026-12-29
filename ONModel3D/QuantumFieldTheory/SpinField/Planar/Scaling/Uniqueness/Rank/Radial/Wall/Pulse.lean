module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Ginibre
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Linarith

/-! A centered dipole is a four-entry row. Its two windows share
the closed radial band obtained from their pointwise supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open Critical Critical.Interaction MeasureTheory
open QFTInfra.Foundation (Point)
open Planar.Recovery.Layer.Match.Sphere (Row)
open Thermal.Bond.Single

def pulse (X : Pulse) : Row where
  index := Fin 2 × Fin 2
  color := Prod.fst
  test i := if i.2 = 0 then X.pair.1 else X.pair.2
  rule z := X.gain * (z (0,0) * z (0,1) + z (1,0) * z (1,1) - X.center)
  continuous := by fun_prop

theorem pulse_apply (X : Pulse) (ω : Field 2) :
    (pulse X).apply ω = X.gain * (X.pair.read ω - X.center) := by
  simp [Row.apply,pulse,Recovery.Layer.Match.Sphere.observe,Thermal.Infrared.Dipole.read,
    magnetic,Complex.mul_re]
  exact Or.inl rfl

theorem pulse_supported {X : Pulse} {b : ℝ} (h : X.supported b) (ha : X.pair.Admissible)
    (hb : 0 < b) (hb' : b < 1/8) :
    Supported interior (pulse X) ∧ Supported {x | radius x ≤ 1/8} (pulse X) := by
  have hc : (pulse X).compact := by
    intro i
    change HasCompactSupport ⇑(if i.2 = 0 then X.pair.1 else X.pair.2)
    split
    · exact ha.1.1
    exact ha.2.1
  have hs (i : (pulse X).index) :
      tsupport ⇑((pulse X).test i) ⊆ {x | radius x ∈ Set.Icc (b/4) (b/2)} := by
    refine closure_minimal ?_ (isClosed_Icc.preimage Stress.Geometry.continuous_radius)
    intro x hx
    have hi : radius x ∈ Set.Ioo (b/4) (b/2) := by
      by_contra he
      apply hx
      change (if i.2 = 0 then X.pair.1 else X.pair.2) x = 0
      split
      · exact (h x he).1
      exact (h x he).2
    exact Set.Ioo_subset_Icc_self hi
  refine ⟨⟨hc,fun i x hx => ?_⟩,⟨hc,fun i x hx => ?_⟩⟩
  · obtain ⟨hl,hu⟩ := hs i hx
    exact ⟨by linarith only [hb,hl],by linarith only [hu,hb']⟩
  exact (hs i hx).2.trans (by linarith only [hb'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end
