module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.VariableRate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Many

/-! Count twelve recorded endpoints for six connections.
The record, its mass and the number of available components are
unchanged when the number of requested pairs grows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six

open StatisticalMechanics Filter MeasureTheory
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Arm (BondState window)
open Stress.Fixed.Gap.Arm.Band (fiber count record
  firstAt first last)
open scoped Classical

variable {A : Finset Site} {s L : ℕ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {δ : ℝ}

/-- Bound the cost on each fiber without dividing by its mass. -/
def PairEstimate (μ : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site)
    (s L : ℕ) (δ : ℝ) : Prop :=
  ∀ ρ : BondState A, ∀ w ∈ choices s L ρ,
    (∑ ω ∈ fiber s L ρ with Matched w ω, Arm.Band.weight μ ω) ≤
      2 ^ count s L ρ * δ ^ 6 * Arm.Band.mass μ s L ρ

private theorem cover (hs : 1 ≤ s) (hL : 64 * s ≤ L) (ρ : BondState A) :
    (∑ ω ∈ fiber s L ρ with BadSix s L ω, Arm.Band.weight μ ω) ≤
      ∑ w ∈ choices s L ρ, ∑ ω ∈ fiber s L ρ with Matched w ω, Arm.Band.weight μ ω := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω hω => ?_
  have hn (w : Pick) (_ : w ∈ choices s L ρ) :
      0 ≤ if Matched w ω then Arm.Band.weight μ ω else 0 :=
    ite_nonneg (Arm.Band.weight_nonneg _ _) le_rfl
  by_cases hb : BadSix s L ω
  · obtain ⟨w, hw, he⟩ := choose_pairs hs hL hb
    rw [(Finset.mem_filter.mp hω).2] at hw
    rw [ite_eq_left hb]
    exact (ite_eq_left he).symm.le.trans (Finset.single_le_sum hn hw)
  · rw [ite_eq_right hb]
    exact Finset.sum_nonneg hn

def toll (k : ℕ) : ℝ := (k : ℝ) ^ 12 * 2 ^ k

theorem PairEstimate.record_bound (h : PairEstimate μ A s L δ)
    (hs : 1 ≤ s) (hL : 64 * s ≤ L) (ρ : BondState A) :
    (∑ ω ∈ fiber s L ρ with BadSix s L ω, Arm.Band.weight μ ω) ≤
      toll (count s L ρ) * Arm.Band.mass μ s L ρ * δ ^ 6 := by
  refine (cover hs hL ρ).trans ((Finset.sum_le_sum (h ρ)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : ((choices s L ρ).card : ℝ) ≤ (count s L ρ : ℝ) ^ 12 :=
    by exact_mod_cast card_choices s L ρ
  refine (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (by positivity) (Arm.Band.mass_nonneg μ s L ρ))).trans_eq ?_
  unfold toll
  ring

theorem PairEstimate.bound (h : PairEstimate μ A s L δ) (hs : 1 ≤ s) (hL : 64 * s ≤ L) :
    (∑ ω : BondState A with BadSix s L ω, Arm.Band.weight μ ω) ≤
      (∑ ρ : BondState A, toll (count s L ρ) * Arm.Band.mass μ s L ρ) * δ ^ 6 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := record s L)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.sum_mul]
  refine Finset.sum_le_sum fun ρ _ => ?_
  rw [Finset.filter_filter]
  simpa only [fiber, Finset.filter_filter, and_comm] using h.record_bound hs hL ρ

def Joint : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 64 * (64 * t) ≤ L → ∀ δ : ℝ, 0 ≤ δ →
    Angle.UniformCross (window t L) (first t L) (last t L) δ →
    PairEstimate (punctured t (4 * L)) (window t L) (64 * t) L (2 * δ)

def JointAll : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 4 * t →
    ∀ L : ℕ, 64 * (64 * t) ≤ L → ∀ n : ℕ, 4 * L ≤ n → ∀ δ : ℝ, 0 ≤ δ →
    Angle.UniformCross (window u L) (firstAt u (64 * t) L) (last u L) δ →
    PairEstimate (punctured t n) (window u L) (64 * t) L (2 * δ)

def BandBound (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 64 * (64*t) ≤ L →
    (∑ ω : BondState (window t L) with BadSix (64*t) L ω, Arm.Band.weight (punctured t (4*L)) ω) ≤
      C * ((t : ℝ) / L) ^ a

def BoundAll (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 4 * t →
    ∀ L : ℕ, 64 * (64 * t) ≤ L → ∀ n : ℕ, 4 * L ≤ n →
      (∑ ω : BondState (window u L) with BadSix (64 * t) L ω, Arm.Band.weight (punctured t n) ω)
        ≤ C * ((t : ℝ) / L) ^ a

theorem JointAll.basic (h : JointAll) : Joint := by
  filter_upwards [h] with t ht L hL
  exact ht t le_rfl (by omega) L hL (4 * L) le_rfl

theorem BoundAll.basic {a : ℝ} (h : BoundAll a) : BandBound a := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with t ht L hL
  exact ht t le_rfl (by omega) L hL (4 * L) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six
end
