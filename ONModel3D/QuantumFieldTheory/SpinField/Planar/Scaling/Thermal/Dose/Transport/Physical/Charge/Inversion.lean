module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Cover
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Magnetic

/-! Inversion carries each component to another component with the same lowest
energy. This uses the action on the algebra of multipliers alone. -/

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


variable {e q : H →L[ℂ] H} {v w : H} {d b : ℝ}

theorem Heated.central (h : Heated M D P C K m) (he : e ∈ D) (hq : q ∈ D) : Commute e q :=
  VonNeumannAlgebra.mem_commutant_iff.mp (h.masa.ge hq) e he

theorem Bottom.under (h : Heated M D P C K m) (hv : Bottom D P K v d e)
    (hq : q ∈ D) (hp : IsStarProjection q) (hfix : q v = v) : e * q = e := by
  have hz := part_orthogonal h hv (sub_mem (one_mem D) hq) hp.one_sub.isIdempotentElem
    hp.one_sub.isSelfAdjoint (show v - q v = 0 by rw [hfix,sub_self])
  rw [mul_sub,mul_one] at hz
  exact (sub_eq_zero.mp hz).symm

theorem Bottom.energy_compare (hv : Bottom D P K v d e)
    (he : K w = (Real.exp (-b) : ℂ) • w) (hw : ‖w‖ = 1) (hf : e w = w) : d ≤ b := by
  have hb := hv.bound w
  rw [hf,he,norm_smul,hw,mul_one,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at hb
  exact neg_le_neg_iff.mp (Real.exp_le_exp.mp hb)

theorem Bottom.energy_equal (hv : Bottom D P K v d e) (hw : Bottom D P K w b e) : d = b :=
  le_antisymm (hv.energy_compare hw.eigen hw.unit hw.own)
    (hw.energy_compare hv.eigen hv.unit hv.own)

variable (S : Stage M D P Ω J C l p) (g : Geometric D J C l)
    (h : Heated M D P C (unitRadial J l p) m)

include S in
private theorem mirror_le (hv : Bottom D P (unitRadial J l p) v d e)
    (hw : Bottom D P (unitRadial J l p) w b (J.push e)) : b ≤ d := by
  refine hw.energy_compare (w := J.act v) ?_ ((J.act.norm_map _).trans hv.unit) ?_
  · have he : J.act (unitRadial J l p v) = unitRadial J l p (J.act v) := by
      have hi := DFunLike.congr_fun S.mirror_unit (J.act v)
      rwa [J.push_apply,J.twice] at hi
    rw [← he,hv.eigen,map_smulₛₗ,Complex.conj_ofReal]
  · rw [J.push_apply,J.twice,hv.own]

include S g h

theorem Bottom.mirror_bottom (hv : Bottom D P (unitRadial J l p) v d e) :
    ∃ w, Bottom D P (unitRadial J l p) w d (J.push e) := by
  obtain ⟨_,_,⟨B⟩⟩ := h.board
  obtain ⟨hq,hp,hc⟩ := h.mirror_projection S g hv.mem ⟨hv.idem,hv.adjoint⟩ hv.commute
  have hn : J.push e ≠ 0 := by
    intro hz
    have hi : J.push e (J.act v) = J.act v := by rw [J.push_apply,J.twice,hv.own]
    have hu := (J.act.norm_map v).trans hv.unit
    rw [← hi,hz,zero_apply,norm_zero] at hu
    exact zero_ne_one hu
  obtain ⟨w,b,q,hw,hw'⟩ := exists_bottom B h.masa.ge h.keeps h.adjoint h.compact h.pos hq
    hp.isIdempotentElem hp.isSelfAdjoint hc hn
  have hq' := hw.under h hq hp hw'
  obtain ⟨hr,hp',hc'⟩ := h.mirror_projection S g hw.mem ⟨hw.idem,hw.adjoint⟩ hw.commute
  have hf : J.push q v = v := by
    refine (hv.atom _ hr hp'.isIdempotentElem hp'.isSelfAdjoint hc').resolve_right fun hz => ?_
    have he := congrArg J.push (part_orthogonal h hv hr hp'.isIdempotentElem hp'.isSelfAdjoint hz)
    rw [J.push_mul,J.push_twice,(h.central hq hw.mem).eq,hq'] at he
    have hy : q w = 0 := by rw [he,J.push_apply,zero_apply,map_zero]
    have hu := hw.unit
    rw [← hw.own,hy,norm_zero] at hu
    exact zero_ne_one hu
  have he := congrArg J.push (hv.under h hr hp' hf)
  rw [J.push_mul,J.push_twice,(h.central hq hw.mem).eq,hq'] at he
  subst q
  have hu : Bottom D P (unitRadial J l p) v d (J.push (J.push e)) := by rwa [J.push_twice]
  have hd : b = d := le_antisymm (mirror_le S hv hw) (mirror_le S hw hu)
  exact ⟨w,hd ▸ hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
