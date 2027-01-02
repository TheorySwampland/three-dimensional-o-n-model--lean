module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Reading
import Mathlib.Tactic.Ring

/-! Identify the logarithmic reference derivative with the same two inverse roots that occur on the displaced legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Finset PowerSeries WordJet TreeJet Reference
open Profile (base unitSeries)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem log_pair {p : X → Direction} (hg : Arm.Graded p) (hp : 0 < base p)
    (x : X) {u : Direction} (hu : p x * (u*u) = 1) (z : Direction) :
    Density.logChange p x z = z * (u*u) := by
  have hv : constantCoeff (unitSeries p x) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,Profile.unit_zero hg]
    exact one_ne_zero
  have he : C (base p)⁻¹ * p x = unitSeries p x := by rw [unitSeries,ite_eq_right hp.ne']
  calc
    Density.logChange p x z =
        (unitSeries p x)⁻¹ * (C (base p)⁻¹ * (z * (p x * (u*u)))) := by
      rw [hu,mul_one]
      rfl
    _ = ((unitSeries p x)⁻¹ * (C (base p)⁻¹ * p x)) * (z * (u*u)) := by ring
    _ = z * (u*u) := by rw [he,PowerSeries.inv_mul_cancel _ hv,one_mul]

variable [Fintype A] {m s j : ℕ} {U : ℤ → Expansion ℕ A X}
    {K : Channel (width m) A} {Y : Signal.Mark → ℕ × Finset Site}
    {mark : Fin 2 → A → ℝ} {p : List Signal.Mark}

local notation "G" => Profile.test U s (-(j:ℤ))

theorem normalized (hc : Consistent U s (-(j:ℤ)))
    (K : Channel (width m) A) (Y : Signal.Mark → ℕ × Finset Site)
    (a : Signal.Mark) (x : X)
    (hp : 0 < base (G (pairTest mark a.2.1))) :
    let u := reciprocal (G (pairTest mark a.2.1)) x
    G (pairTest mark a.2.1) x * (u*u) = 1 := by
  have he := Relay.Positive.pair_eq hc K Y mark a
  have hr := Leaf.normalizer_square K Y mark U s _ x a (he.symm ▸ hp)
  rw [he,Relay.Positive.divisor_eq hc] at hr
  exact hr

theorem log_reference (hc : Consistent U s (-(j:ℤ)))
    (x y : X) (V : X → X → (↥(box (j^2)) → A) → Direction) (c : Site) (i : Survey.Index p)
    (hp : 0 < base (G (pairTest mark (p.get i).2.1))) :
    let u := reciprocal (G (pairTest mark (p.get i).2.1)) x
    reference (Survey.panel K Y mark p) U s j V x y c i =
      Density.hole U s j V x y c (Survey.reference K Y mark p i) * (u*u) := by
  intro u
  change Density.logChange (G (Survey.reference K Y mark p i)) x _ = _
  rw [← reference_read p mark K Y hc i]
  exact log_pair (Profile.test_graded _ _ _ _) hp x (normalized hc K Y (p.get i) x hp) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
