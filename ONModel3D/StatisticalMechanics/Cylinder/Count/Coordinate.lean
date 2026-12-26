module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Integer
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Finite
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Energy

/-! The transfer and oscillator series on an exponential coordinate. The Casimir translation is applied before taking the transfer exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set Filter

variable {N d L : ℕ+} {β ρ c lead : ℝ} {R : Action N d} {p : Option Momentum}
variable {u v A M ε : ℝ}

def actual (β ρ lead c : ℝ) (L : ℕ+) (R : Action N d) (p : Option Momentum) : Series ℝ where
  m E := Module.finrank ℂ (copies β lead L R p {E})
  x E := Real.exp (-(L.val * E - shift ρ c L))

def model (R : Action N d) (p : Option Momentum) :
    Series {a : Occupation // MatchesMomentum p a} where
  m a := multiplicity R a.val
  x a := Real.exp (-frequency a.val)

theorem actual_point (hv : IsVacuumValue N L β lead) (hA : shift ρ c L ≤ A) (E : ℝ)
    (h : (actual β ρ lead c L R p).m E ≠ 0) :
    (actual β ρ lead c L R p).x E ∈ Icc 0 (Real.exp (max 0 A)) := by
  have he := Copy.energy_nonneg hv R p E h
  exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) L.val) he, hA, le_max_right (0 : ℝ) A])⟩

theorem model_point (R : Action N d) (p : Option Momentum) (A : ℝ)
    (a : {a : Occupation // MatchesMomentum p a}) :
    (model R p).x a ∈ Icc 0 (Real.exp (max 0 A)) :=
  ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr
    ((neg_nonpos.mpr (Energy.frequency_nonneg _)).trans (le_max_left _ _))⟩

theorem exp_window {x : ℝ} :
    Real.exp (-x) ∈ Ioo (Real.exp (-v)) (Real.exp (-u)) ↔ x ∈ Ioo u v := by
  simp only [mem_Ioo, Real.exp_lt_exp, neg_lt_neg_iff, and_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
