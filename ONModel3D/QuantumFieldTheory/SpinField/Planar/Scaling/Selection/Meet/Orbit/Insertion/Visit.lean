module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Realize
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Bridge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! At the first transition the visit bound directly controls the
conditional factorization error of the stationary channel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference MeasureTheory NonGaussian Stress.Fixed
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)

theorem from_visits {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {m : ℕ} {K : Channel (width m) A} {q : Letters A}
      (hc : Mixing.Interior K) (hk : K.push q = q) (e : Estimates hk),
      Restart.Tagged.Visits ν δ hc q → Screen e := by
  obtain ⟨δ,C,c,hδ,hC,hc',h⟩ := extended_prediction hν Current.bounded_twist
  refine ⟨δ,hδ,?_⟩
  intro A _ _ _ _ m K q hc hk e hv
  refine screen hc e hC hc' ?_
  intro l n j N hl hn hj hN B a ha
  exact h (q := q.toMeasure) (K := Terminal.rule hc) (m := l) le_rfl
    (by omega) hj hN (fun _ => hv 0 n hn) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
