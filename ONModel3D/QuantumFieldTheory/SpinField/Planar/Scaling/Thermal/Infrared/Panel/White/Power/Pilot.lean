module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Branch
import Mathlib.Tactic.Linarith

/-! A fixed family of two-radius pilot answers for this grid.
Only stopped indices can contribute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Gap.Report (Test)
open White.Energy
local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {R : ℕ} {N : ℝ} (t : Grid (XY.freeState b) R N)
    {i : ℕ} {o : Site}

def pilot (p : Site × ℕ) (σ : Ω) (j : Fin 2) :=
  if p.2 < t.f then Compare.Window.pilot b p.1 (t.length p.2) σ j else 0

def benefitAt (f : Ω → ℝ) (L : Finset Site) (J : Finset (Site × ℕ)) :=
  Answer.tableBenefit (XY.freeState b).toMeasure L f (fun p : J => t.pilot p) t.θ

def Bounded : Prop := ∀ p i, Test (fun σ => t.θ * t.pilot p σ i) 1

theorem pilot_eq (o : Site) (hi : i < t.f) :
    t.pilot (o,i) = Compare.Window.pilot b o (t.length i) := by
  funext σ j
  exact ite_eq_left hi

theorem pilot_local (o : Site) (hi : i < t.f) (j : Fin 2) :
    DependsOn (fun σ => t.θ * t.pilot (o,i) σ j)
      (↑(neighborhood (move o (box (2*t.length i)))) : Set Site) := by
  rw [t.pilot_eq o hi]
  exact (Compare.Window.response_local b o (show t.length i ≤ 2*t.length i by omega)
    t.θ j).mono (Finset.coe_subset.mpr Finset.sdiff_subset)

theorem wall_mass (hm : (R:ℝ) * m b ≤ 1) (hi : i < t.f) :
    (8:ℝ) * t.outerRadius i * m b ≤ 1 := by
  have he : (8:ℝ) * t.outerRadius i ≤ R := by exact_mod_cast t.outer_bound hi
  exact (mul_le_mul_of_nonneg_right he (m_nonneg (Length.in_band b.property))).trans hm

theorem length_le (hi : i < t.f) : t.length i ≤ R := by
  have h₁ := t.trial_le_outer i
  have h₂ := t.outer_bound hi
  omega

theorem length_mass (hm : (R:ℝ) * m b ≤ 1) (hi : i < t.f) :
    (t.length i:ℝ) * m b ≤ 1 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (t.length_le hi))
    (m_nonneg (Length.in_band b.property))).trans hm

theorem bounded (ht : Current.BoundedTwist) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {b : Length.Band} {R : ℕ} {N : ℝ} (t : Grid (XY.freeState b) R N),
      (R:ℝ)*m b ≤ 1 → t.θ*B ≤ 1 → t.Bounded := by
  obtain ⟨B,hB,h⟩ := Compare.Window.bounded ht
  refine ⟨B,hB,?_⟩
  intro b R N t hm hθ p j
  by_cases hi : p.2 < t.f
  · have hp := (t.start p.2).1.trans (t.start p.2).2
    simpa only [pilot,ite_eq_left hi] using
      h b p.1 _ hp (t.length_mass hm hi) t.θ t.theta_pos hθ j
  simp only [pilot,ite_eq_right hi,mul_zero]
  exact ⟨measurable_const,fun _ => (abs_zero.le.trans zero_le_one)⟩

theorem benefit_empty (f : Ω → ℝ) (L : Finset Site) :
    t.benefitAt f L ∅ = benefit (XY.freeState b).toMeasure L f :=
  Answer.tableBenefit_empty _ _ _ _ _

theorem benefit_bounds (hb : t.Bounded) {f : Ω → ℝ} (hf : Test f 1)
    (L : Finset Site) (J : Finset (Site × ℕ)) :
    t.benefitAt f L J ∈ Set.Icc (0:ℝ) 1 := by
  have hm : ∀ p : J, ∀ i, Test (fun σ => t.θ * t.pilot p σ i) 1 := fun p => hb p
  exact ⟨(benefit_nonneg _ _ _).trans (Answer.benefit_le_tableBenefit _ _ hf hm),
    (Answer.tableBenefit_le _ _ hf hm).trans_eq probReal_univ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
