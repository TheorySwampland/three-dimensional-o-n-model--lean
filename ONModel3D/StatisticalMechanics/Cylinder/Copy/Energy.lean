module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Basic
import Mathlib.Tactic

/-! The common vacuum normalizes all nonzero copies to nonnegative
energy. A nonzero copy has a nonzero wave in its image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open Module

variable {N d L : ℕ+} {β lead E : ℝ} {R : Action N d} {p : Option Momentum}
    {F : Carrier d →ₗ[ℂ] Wave N L}

theorem exists_wave (hF : IsCopy β lead R p E F) (hne : F ≠ 0) :
    ∃ f : Wave N L, f ≠ 0 ∧ IsEigenfunction β (lead * Real.exp (-E)) f ∧ HasMomentum p f := by
  have hx : ∃ x, F x ≠ 0 := by
    by_contra! he
    exact hne (LinearMap.ext he)
  obtain ⟨x,hx⟩ := hx
  exact ⟨F x,hx,hF.2 x⟩

theorem nonneg (hv : IsVacuumValue N L β lead)
    (h : copies β lead L R p {E} ≠ ⊥) : 0 ≤ E := by
  obtain ⟨F,hF,hne⟩ := (Submodule.ne_bot_iff _).mp h
  obtain ⟨f,hf,he,_⟩ := exists_wave (mem_singleton.mp hF) hne
  have hl : lead * Real.exp (-E) ≤ lead := hv.2.2 ⟨f,hf,he⟩
  have hu : Real.exp (-E) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hv.1
    rwa [mul_one]
  exact neg_nonpos.mp (Real.exp_le_one_iff.mp hu)

theorem energy_nonneg (hv : IsVacuumValue N L β lead) (R : Action N d) (p : Option Momentum)
    (E : ℝ) (h : Module.finrank ℂ (copies β lead L R p {E}) ≠ 0) : 0 ≤ E := by
  refine nonneg (R := R) (p := p) hv fun he => h ?_
  rw [he,finrank_bot]

theorem no_negative (hv : IsVacuumValue N L β lead) (R : Action N d)
    (p : Option Momentum) (hE : E < 0) :
    copies β lead L R p {E} = ⊥ :=
  by_contra fun h => hE.not_ge (nonneg hv h)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
