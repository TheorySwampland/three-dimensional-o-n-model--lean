module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Increment

/-! Domain propagation along a half-sided path at one fixed origin.
The relative modular motion on the dyadic samples is a translated
copy of one and the same flow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M A : VonNeumannAlgebra E} {Ω x : E} {Q : Flow (Motion E)} {H : Motion E}

def sample (Ω : E) (M : VonNeumannAlgebra E) (n : ℕ) : Motion E :=
  boostAt Ω M (1 + ((2:ℝ)^n)⁻¹)

def shiftedCut (M : VonNeumannAlgebra E) (Q : Flow (Motion E)) (H : Motion E) (a : ℝ) :=
  conjugate H (conjugate (Q a) M)

variable (h : Path (canonical Ω) M A Q) (hh : H Ω = Ω)

include h hh

theorem adjusted (a : ℝ) : Path (canonical Ω) (conjugate H M)
    (shiftedCut M Q H a) ((Flow.conj H Q).scale a) where
  fix t := by
    have hi : H⁻¹ Ω = Ω := H.injective ((H.apply_symm_apply _).trans hh.symm)
    change H (Q (a*t) (H⁻¹ Ω)) = Ω
    rw [hi, show Q (a*t) Ω = Ω from h.fix _, hh]
  move := by
    change conjugate (H * Q (a*1) * H⁻¹) (conjugate H M) = _
    rw [mul_one, conjugate_mul, conjugate_inv, conjugate_mul]
    rfl
  scale r hr t := by
    rw [(canonical Ω).covariant _ H hh r hr]
    change _ * (H * Q (a*t) * H⁻¹) = H * Q (a*(r*t)) * H⁻¹ * _
    rw [mul_left_comm a r t]
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc ((canonical Ω).boost M r) (Q (a*t)), h.scale _ hr, mul_assoc]

theorem shifted_standard (hm : StandardAt M Ω) (a : ℝ) :
    StandardAt (shiftedCut M Q H a) Ω :=
  (hm.transport (show Q a Ω = Ω from h.fix a) rfl).transport hh rfl

theorem bounded_iff (hm : Bounded (sample Ω (conjugate H M)) x) (a : ℝ) :
    Bounded (sample Ω (shiftedCut M Q H a)) x ↔
      Bounded (intervals (Flow.conj H Q) a) x := by
  have he (n : ℕ) : sample Ω (shiftedCut M Q H a) n =
      intervals (Flow.conj H Q) a n * sample Ω (conjugate H M) n :=
    (adjusted h hh a).ratio (r := 1 + ((2:ℝ)^n)⁻¹) (by positivity)
  rw [funext he]
  exact Bounded.right hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum
end
