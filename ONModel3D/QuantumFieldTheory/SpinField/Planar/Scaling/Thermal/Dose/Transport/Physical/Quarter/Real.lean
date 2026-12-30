module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter.Boost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Interval
import UniqueCFT.Conformal.Modular.Covariance

/-! The modular group of the unit interval expressed in the original time and
the time continued from the reflected translation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate)
open UniqueCFT.Diamond.Domain (TubeAxis)
open Real (log)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F P D : VonNeumannAlgebra E} {Ω : E} {l u : Flow (Motion E)}

theorem Cones.real_boost (h : Cones Ω F P D l u) (hl : ∀ t, l t Ω = Ω) (hu : ∀ t, u t Ω = Ω)
    {U : VonNeumannAlgebra E} (k : StandardAt U Ω)
    (he : conjugate (u (-1) * l (log 2)) D = U) :
    ∃ A : TubeAxis E, (∀ (t : ℝ) x, A.act t x = turn (mirror k) (u (-t)) x) ∧
      ∀ r ∈ Set.Ioo (-1:ℝ) 1, ∀ x, l (-log (1-r^2)) (u r x) =
        A.act r (motion (standard k.1 k.2) (log ((1+r)/(1-r))) x) := by
  obtain ⟨q,s,ht,hr,A,hA⟩ := h.triangle
  have hc : (u (-1) * l (log 2)) Ω = Ω := (congrArg (u (-1)) (hl _)).trans (hu _)
  have hm := mirror_transport h.middle k hc he
  have hj (g : Motion E) : turn (mirror k) g = u (-1) * l (log 2) *
      turn (mirror h.middle) ((u (-1) * l (log 2))⁻¹ * g * (u (-1) * l (log 2))) *
        (u (-1) * l (log 2))⁻¹ := by
    generalize u (-1) * l (log 2) = c at hm
    apply LinearIsometryEquiv.ext
    intro x
    obtain ⟨y,rfl⟩ := c.surjective x
    change (mirror k).act (g ((mirror k).act (c y))) =
      c ((mirror h.middle).act (c.symm (g (c ((mirror h.middle).act (c.symm (c y)))))))
    rw [c.symm_apply_apply,← hm,← hm,c.apply_symm_apply]
  have hk (v : ℝ) : turn (mirror k) (u v) = q v := (hj _).trans (ht.symmetric_translation hr v)
  refine ⟨A,fun t x => by rw [hk,hA],fun r hr x => ?_⟩
  have hb := (unitary_covariant h.middle.1 h.middle.2 (U := u (-1) * l (log 2)) he hc k.1 k.2 _).trans
    (ht.symmetric_boost hr)
  have hw : l (-log (1-r^2)) * u r =
      q (-r) * unitary (standard k.1 k.2) (log ((1+r)/(1-r))) := by
    rw [hb,← mul_assoc,← mul_assoc,← q.add,neg_add_cancel,q.zero,one_mul]
  rw [hA]
  exact DFunLike.congr_fun hw x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
