module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Factor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Lowest
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Power

/-! The inversion permutes the reducing projections. Each component is stable under
the conjugate heat, so its lowest vector has an explicit value on a tangent plane. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}


variable (S : Stage M D P Ω J C l p) (g : Geometric D J C l)
    (h : Heated M D P C (unitRadial J l p) m) {q : H →L[ℂ] H}

include S in
theorem Stage.mirror_unit : J.push (unitRadial J l p) = unitRadial J l p := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [J.push_apply,unitRadial,S.heats.radial_mirror ⟨unit_mem.1,unit_mem.2.le⟩,J.twice]

include S g h

theorem Heated.mirror_projection (hq : q ∈ D) (hp : IsStarProjection q)
    (hc : Commute q (unitRadial J l p)) :
    J.push q ∈ D ∧ IsStarProjection (J.push q) ∧ Commute (J.push q) (unitRadial J l p) := by
  have hC : C.push q = q := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [C.push_apply,h.real_keeps (h.projection_keeps hq hp.isIdempotentElem hp.isSelfAdjoint),C.twice]
  refine ⟨by simpa only [hC] using g.flip q hq,⟨?_,?_⟩,?_⟩
  · rw [IsIdempotentElem,← J.push_mul,hp.isIdempotentElem.eq]
  · rw [IsSelfAdjoint,← J.push_star,hp.isSelfAdjoint.star_eq]
  · have hi := J.push_commute hc.eq
    rwa [S.mirror_unit] at hi

theorem Heated.commute_push (hq : q ∈ D) (hp : IsStarProjection q)
    (hc : Commute q (unitRadial J l p)) {a : ℝ} (ha : 0 ≤ a) :
    Commute q (J.push (p a)) := by
  obtain ⟨hq',hp',hc'⟩ := h.mirror_projection S g hq hp hc
  have hw : Commute (J.push q) (p a) :=
    ContinuousLinearMap.ext (h.commute_heat S g hq' hp' hc' ha)
  have he := J.push_commute hw.eq
  rwa [J.push_twice] at he

theorem Bottom.lowest {v : H} {d : ℝ} (hv : Bottom D P (unitRadial J l p) v d q)
    {a : ℝ} (ha : 0 ≤ a) :
    l (Real.log (1 + a)) (J.push (p a) v) = ((1 + a) ^ (-d) : ℝ) • v := by
  let W := LinearMap.range q.toLinearMap
  have hp : IsStarProjection q := ⟨hv.idem,hv.adjoint⟩
  refine S.heats.lowest (W := W) (d := d) ?_ ?_ ?_ ?_ ⟨v,hv.own⟩ ?_ ha
  · rintro s hs _ ⟨x,rfl⟩
    exact h.radial_bound S hv.commute hv.bound hs x
  · rintro b hb _ ⟨x,rfl⟩
    exact ⟨p b x,h.commute_heat S g hv.mem hp hv.commute hb x⟩
  · rintro b hb _ ⟨x,rfl⟩
    exact ⟨J.push (p b) x,DFunLike.congr_fun (h.commute_push S g hv.mem hp hv.commute hb).eq x⟩
  · rintro t _ ⟨x,rfl⟩
    exact ⟨l t x,h.commute_scale S g hv.mem hp hv.commute t x⟩
  · intro s hs
    exact S.heats.radial_power (e := d) (hv.eigen.trans (Complex.coe_smul _ _)) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
