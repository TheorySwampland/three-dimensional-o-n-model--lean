module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.SignKernel
public import NonzeroQFT.Griffiths

/-! Free-boundary signs in the projected environment and the unweighted
Boolean magnetization for a positive exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

def freeFactor (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b : Assignment Λ) : ℝ :=
  weight β Λ 0 (signs u (fun i => σ i.val) b)

def freeMass (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) : ℝ :=
  ∑ b : Assignment Λ, freeFactor u β σ b

def freeChance (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b : Assignment Λ) : ℝ :=
  freeFactor u β σ b / freeMass u β Λ σ

theorem freeFactor_pos (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b : Assignment Λ) :
    0 < freeFactor u β σ b := Real.exp_pos _

theorem freeMass_pos (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    0 < freeMass u β Λ σ :=
  Finset.sum_pos (fun _ _ => freeFactor_pos _ _ _ _) Finset.univ_nonempty

theorem freeChance_pos (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b : Assignment Λ) :
    0 < freeChance u β σ b := div_pos (freeFactor_pos _ _ _ _) (freeMass_pos _ _ _ _)

theorem sum_freeChance (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    ∑ b : Assignment Λ, freeChance u β σ b = 1 := by
  simp only [freeChance,← Finset.sum_div]
  exact div_self (freeMass_pos u β Λ σ).ne'

theorem continuous_freeFactor (u : Spin N) (β : ℝ) (b : Assignment Λ) :
    Continuous (fun σ => freeFactor u β σ b) :=
  (continuous_weight β Λ 0).comp (continuous_signs u b)

theorem continuous_freeMass (u : Spin N) (β : ℝ) (Λ : Finset Site) :
    Continuous (freeMass u β Λ) :=
  continuous_finsetSum _ fun _ _ => continuous_freeFactor _ _ _

theorem continuous_freeChance (u : Spin N) (β : ℝ) (b : Assignment Λ) :
    Continuous (fun σ => freeChance u β σ b) :=
  (continuous_freeFactor u β b).div (continuous_freeMass u β Λ) (fun _ => (freeMass_pos _ _ _ _).ne')

def signAt (b : Assignment Λ) (x : Site) : ℝ := if hx : x ∈ Λ then sign (b ⟨x,hx⟩) else 1

def plusMag (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) (x : Site) : ℝ :=
  ∑ b : Assignment Λ, signAt b x * chance u β (positive u σ) b

theorem continuous_plusMag (u : Spin N) (β : ℝ) (Λ : Finset Site) (x : Site) :
    Continuous fun σ => plusMag u β Λ σ x :=
  continuous_finsetSum _ fun b _ => continuous_const.mul
    ((continuous_chance u β b).comp (continuous_positive u))

theorem plusMag_out (u : Spin N) (β : ℝ) (σ : SpinConfiguration N)
    {x : Site} (hx : x ∉ Λ) : plusMag u β Λ σ x = 1 := by
  simp only [plusMag,signAt,dite_eq_right hx,one_mul,sum_chance]

theorem abs_signAt (b : Assignment Λ) (x : Site) : |signAt b x| = 1 := by
  by_cases hx : x ∈ Λ
  · cases hb : b ⟨x,hx⟩ <;> simp [signAt,hx,hb,sign]
  · simp [signAt,hx]

theorem abs_plusMag (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N)
    (x : Site) : |plusMag u β Λ σ x| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,abs_signAt,abs_of_pos (chance_pos _ _ _ _),one_mul,sum_chance,le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
