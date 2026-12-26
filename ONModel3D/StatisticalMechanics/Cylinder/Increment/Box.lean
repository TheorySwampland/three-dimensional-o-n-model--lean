module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Phase

/-! Identification of a unit-thickness box with the finite horizontal window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

variable {M : ℕ} {c : ℝ}

open PhaseDiagram
open FixedCenter.Large (prismMap)
variable {ν : ProbabilityMeasure (SpinConfiguration N)}

open Stiffness (HasSymbol HasSpinAmplitude IsPhase IsScaleRegular spinKernel zone momentumSq)
open Stiffness.Ward (Reads)

variable {K : Site → ℝ} {F : Stiffness.Momentum → ℂ}

def shape (M : ℕ) : Fin 3 → ℕ := ![1,M,M]

theorem tile_sum (M : ℕ) (g : Site → ℝ) :
    (∑ x ∈ Stiffness.Spectrum.box (shape M), g x) = ∑ i : Grid M, g (tile i) := by
  symm
  refine Finset.sum_bij (fun i _ => tile i) (fun i _ => ?_) ?_ ?_ (fun i _ => rfl)
  · rw [Stiffness.Spectrum.mem_box]
    intro k
    fin_cases k <;> simp [tile,site,shape]
  · intro i _ j _ he
    have h₁ : (i.1.val : ℤ) = j.1.val := congrFun he 1
    have h₂ : (i.2.val : ℤ) = j.2.val := congrFun he 2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro x hx
    rw [Stiffness.Spectrum.mem_box] at hx
    have hz : 0 ≤ x 0 ∧ x 0 < (1:ℤ) := hx 0
    have hi : 0 ≤ x 1 ∧ x 1 < (M:ℤ) := hx 1
    have hj : 0 ≤ x 2 ∧ x 2 < (M:ℤ) := hx 2
    refine ⟨(⟨(x 1).toNat, by omega⟩,⟨(x 2).toNat,by omega⟩),Finset.mem_univ _,?_⟩
    funext k
    fin_cases k <;> simp [tile,site] <;> omega

def sheet (M : ℕ) (k : Stiffness.Momentum) := Stiffness.Spectrum.weight (shape M) k

theorem sheet_nonneg (M : ℕ) (k : Stiffness.Momentum) : 0 ≤ sheet M k :=
  Stiffness.Spectrum.weight_nonneg _ _

theorem continuous_sheet (M : ℕ) : Continuous (sheet M) :=
  Stiffness.Spectrum.continuous_weight _

theorem balanced_sum (K : Site → ℝ) (a : ℕ →₀ ℝ) (M : ℕ) :
    (∑ x ∈ Stiffness.Spectrum.box (shape M), ∑ y ∈ Stiffness.Spectrum.box (shape M),
      balanced K a (x-y)) = ∑ i : Grid M, ∑ j : Grid M, sliceEval K a (tile j-tile i) := by
  simp only [tile_sum,balanced, neg_sub,← Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  ring

theorem packet_integral (hK : ∀ x, K (-x) = K x) (hF : HasSymbol K 0 F)
    (a : ℕ →₀ ℝ) (M : ℕ) (hM : 0 < M) :
    (∫ k in zone, sheet M k * (wave a (k 0) * (F k).re)) =
      ((2 * Real.pi)^3 * (M : ℝ)^2) * packet K M a := by
  have he := integral_weight_re (reads_series hK (reads_direct hF) a) (shape M)
  simp only [Complex.re_ofReal_mul,balanced_sum] at he
  refine he.trans ?_
  unfold packet
  have hp : 0 < (M : ℝ) := by exact_mod_cast hM
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
