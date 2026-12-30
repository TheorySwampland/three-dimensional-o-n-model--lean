module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Advance
public import UniqueCFT.Entropy.Pulse.NotchTransport
public import UniqueCFT.Entropy.Pulse.Antiunitary

/-! The two estimates for an advance persist on a shorter interval and
under unitary or antiunitary changes of coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q R X Y L N D : VonNeumannAlgebra H} {k : ℝ≥0∞}

open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_mono conjugate_inv conjugate_commutant)

theorem Advance.restrict (a : Advance Ω P Q Y k) (v : Vacuum Ω) (h : P ≤ R) (hr : R ≤ Q) :
    Advance Ω P R Y k where
  mono := h
  apart hy := (a.apart hy).mono hr le_rfl
  out hy := (chargeAt_le_of_interval v.unit le_rfl hr hy (a.apart hy)).trans (a.out hy)
  inward hy := (chargeAt_le_of_interval v.unit (anti hr) le_rfl
    (anti (hy.trans h)) (anti hy)).trans (a.inward hy)

private theorem carry (a : Advance Ω P Q Y k)
    (f : VonNeumannAlgebra H → VonNeumannAlgebra H)
    (hm : ∀ A B, f A ≤ f B ↔ A ≤ B)
    (hc : ∀ A, (f A).commutant = f A.commutant)
    (ht : ∀ A B C, chargeAt Ω (f A) (f B) (f C) = chargeAt Ω A B C) :
    Advance Ω (f P) (f Q) (f Y) k := by
  have ha (A B : VonNeumannAlgebra H) : Apart (f A) (f B) ↔ Apart A B := by
    rw [Apart,hc,hm]
    rfl
  refine ⟨(hm _ _).mpr a.mono,fun h => (ha _ _).mpr (a.apart ((ha _ _).mp h)),fun h => ?_,fun h => ?_⟩
  · rw [ht]
    exact a.out ((ha _ _).mp h)
  · rw [hc,hc,ht]
    exact a.inward ((hm _ _).mp h)

theorem Advance.conjugate (a : Advance Ω P Q Y k) (hΩ : ‖Ω‖ = 1)
    (u : Motion H) (hu : u Ω = Ω) :
    Advance Ω (conjugate u P) (conjugate u Q) (conjugate u Y) k := by
  refine carry a (UniqueCFT.Geometry.Wedge.conjugate u) ?_
    (conjugate_commutant u) (chargeAt_fixed u hΩ hu)
  intro A B
  exact ⟨fun h => by simpa only [conjugate_inv] using conjugate_mono u⁻¹ h,fun h => conjugate_mono u h⟩

theorem Advance.image (a : Advance Ω P Q Y k) (hΩ : ‖Ω‖ = 1)
    (J : Conjugation H) (hv : J.act Ω = Ω) :
    Advance Ω (J.image P) (J.image Q) (J.image Y) k := by
  refine carry a J.image ?_ (fun A => (J.image_commutant A).symm) ?_
  · intro A B
    exact ⟨fun h => by simpa only [J.image_twice] using J.image_mono h,J.image_mono⟩
  · intro A B C
    simpa only [hv] using J.charge_eq hΩ A B C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
