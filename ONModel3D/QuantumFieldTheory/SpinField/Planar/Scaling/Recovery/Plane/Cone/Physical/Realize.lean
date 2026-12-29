module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Preparation

/-! A whole-plane preparation by finite digit readings is realized by
a preparation in the physical Hilbert space with the same heat gaps. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light

/-- Lift a discrete whole-plane preparation to the physical Hilbert space. -/
theorem discrete_prepared {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop) {ξ : Ultra.sections (Plane.family ν)}
    (hξ : Plane.Discrete hν t ξ) :
    ∃ x, Plane.Prepared hν (Plane.nested_le U hW) ht x ∧
      Ultra.vector U ξ = Plane.toWhole hν hW ht x := by
  classical
  induction hξ with
  | vacuum =>
    exact ⟨_,.vacuum,(Plane.toWhole_origin hν hW ht).symm⟩
  | delay _ hs ih =>
    obtain ⟨x,hx,he⟩ := ih
    refine ⟨_,hx.delay hs,?_⟩
    rw [Plane.toWhole_heat hν hW ht hs,← he,Ultra.operator_vector]
  | insert _ hs hT ih =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨R,K,hR,_,hlocal⟩ := hT
    choose B hB hfixed using hlocal
    obtain ⟨X,hX,hg,_⟩ := Position.digit_lift hν U hW hfixed
    have hP : Plane.Framed (Plane.nested U W) t (fun n _ => B n) :=
      ⟨R,hR,.of_forall fun p => hB p.1⟩
    refine ⟨_,hx.insert hs hP hX,?_⟩
    rw [Plane.toWhole_observe_heat hν hW ht hs hP hX,hg,← he,
      Ultra.operator_vector,Ultra.operator_vector]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
