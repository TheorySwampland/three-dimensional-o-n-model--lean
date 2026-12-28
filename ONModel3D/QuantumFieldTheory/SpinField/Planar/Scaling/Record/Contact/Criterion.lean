module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Witness

/-! A bridge criterion for excluding charge contact. Once
one-sided comparison is established, both marked estimates are
needed only on a common flat sequence converging to contact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter NonGaussian Axis
open IntegerCharge.Growth.History (State)
open Threshold (axial)

/-- Charge and ordinary susceptibility conclusions on every radius. -/
structure Bounds (ν : State) : Prop where
  charge : ∃ δ A : ℝ, 0 < δ ∧ 1 ≤ A ∧ ∀ R : ℕ, Charge.Regular (Charge.mass ν) δ A R
  moment : ∃ b : ℝ, 0 < b ∧ ∀ᶠ j in atTop, b ≤ secondMoment ν j
  deficit : ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ R in atTop, ζ ≤ Charge.gap ν R
  growth : ∃ η c C : ℝ, 0 < η ∧ η ≤ 1/8 ∧ 0 < c ∧ 0 < C ∧
    ∀ r R : ℕ, 1 ≤ r → r ≤ R →
      c * ((R : ℝ)/r)^(3/2+η) ≤ boxSum ν R / boxSum ν r ∧
      boxSum ν R / boxSum ν r ≤ C * ((R : ℝ)/r)^(2-η) ∧
      c * ((R : ℝ)/r)^(1+η) * axial ν R ≤ axial ν r ∧
      axial ν r ≤ C * ((R : ℝ)/r)^(3/2-η) * axial ν R

variable {ν : State} {V : Annulus} {p A d K : ℝ} {B : ℕ}

theorem bounds_iff (hν : IsFreeBoundaryState betaChi ν) :
    Bounds ν ↔ ¬ ∃ u : ℕ → ℕ, Concentrated ν u := by
  constructor
  · rintro h ⟨u,hu⟩
    exact hu.failure hν ((charge_criterion hν).mpr h.charge)
  · intro h
    rcases powers_or_contact hν with ⟨h₁,h₂,h₃,h₄⟩ | ⟨u,hu,h₁,h₂,h₃⟩
    · exact ⟨h₁,h₂,h₃,h₄⟩
    exact (h ⟨u,hu,h₁,h₂,h₃⟩).elim

theorem absolute (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 < K) (hr : Retain ν V B K)
    (hd : 0 < d) (hc : Cross ν V d) :
    ∃ δ c : ℝ, 0 < δ ∧ δ < 1/2 ∧ 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
      c * (R : ℝ)^(3/2+δ) ≤ boxSum ν R ∧
      ∀ x ∈ box R, c * (R : ℝ)^(-3/2+δ) ≤ twoPoint ν x := by
  obtain ⟨M,hM,hw⟩ := weight_comparison hν hp hA hg hm hK.le hr hd hc
  exact strict_of_weight hν hM hw

theorem obstruction (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 < K) (hr : Retain ν V B K)
    (hd : 0 < d) (hc : InteriorMass ν V d) (hn : ¬ Bounds ν) :
    ∃ (u : ℕ → ℕ) (M : ℝ), 0 < M ∧ Flat ν u M ∧ Concentrated ν u ∧
      (¬ Late ν V u ∨ ¬ Saving ν V u) := by
  obtain ⟨U,hU,ho⟩ := occupation hν hp hA hg hm
  obtain ⟨M,hM,hw⟩ := comparison hν hd hc.cross (single hν hm hK.le hU.le hr ho)
  obtain ⟨v,hv⟩ := not_not.mp (mt (bounds_iff hν).mpr hn)
  obtain ⟨u,hf,h⟩ := flat_contact hν hM hw (hv.failure hν)
  have hM' := mul_pos two_pos hM
  refine ⟨u,2*M,hM',hf,h,or_iff_not_imp_left.mpr fun ha hb => ?_⟩
  exact exclude_flat hν hm hK hU hd hr ho hc h.increasing.tendsto_atTop hM' hf
    (not_not.mp ha) hb

theorem bounds (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 < K) (hr : Retain ν V B K)
    (hd : 0 < d) (hc : InteriorMass ν V d)
    (ht : ∀ u M, 0 < M → Flat ν u M → Concentrated ν u → Late ν V u ∧ Saving ν V u) :
    Bounds ν := by
  by_contra hn
  obtain ⟨u,M,hM,hf,h,he⟩ := obstruction hν hp hA hg hm hK hr hd hc hn
  obtain ⟨hl,hq⟩ := ht u M hM hf h
  exact he.elim (· hl) (· hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
