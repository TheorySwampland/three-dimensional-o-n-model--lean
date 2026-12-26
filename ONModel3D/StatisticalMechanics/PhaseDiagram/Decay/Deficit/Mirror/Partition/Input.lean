module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Partition.Projection

/-! Two uniform inputs on a block. Both are available simultaneously on fast records,
with the same size parameter for all parts of a partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Block

open Finset
open MeasureTheory
open Price (mem_coarse factor)
open Price renaming coarse → cutTo
open Mixed (mass bill Fixed)

variable {ι : Type} [DecidableEq ι] {D A C : Finset ι}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B Y : ℝ} {W n : ℕ}

open Cumulant.Count (kernel)

/-- Estimates on one block and its two sides, for any number of endpoints up to `n`. -/
structure Input (a b : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n W g : ℕ)
    (B Y : ℝ) : Prop where
  y : 0 ≤ Y
  w : 1 ≤ W
  bnd : 1 ≤ B
  point : ∀ p : ℤ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι →
    Fintype.card ι ≤ n → ∀ (x : ι → Site) (A C : Finset ι), Price.Plane p g x A →
      (A = ∅ ∨ A = univ → C.Nonempty) →
      |kernel a b ν x| ≤ factor a b ν n W Y (cutTo C A) (fun i => x i) *
        factor a b ν n W Y (cutTo C Aᶜ) (fun i => x i)
  square : ∀ (ι Z : Type) [Fintype ι] [DecidableEq ι] [DecidableEq Z], Fintype.card ι ≤ n →
    ∀ (X : Finset (ι → Site)) (p : (ι → Site) → Z) (C : Finset ι) (o : ι → Site), Fixed X p C →
      (∀ x ∈ X, ∀ i c, |(x i c:ℝ) - o i c| ≤ W) →
        mass X p (factor a b ν n W Y C) ^ 2 ≤ bill B W Y n (Fintype.card ι) #C

theorem record_input {β ρ : ℝ} (h : Setting β ν i j) (hρ₀ : 0 ≤ ρ)
    (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, ∃ B ≥ (1:ℝ), 15 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R →
      IsRecord (double i j ν) ρ C₀ R → ∀ W : ℕ, 1 ≤ W → W ≤ R →
        ∀ g : ℕ, ⌊(W:ℝ)/(n:ℝ)^20⌋₊ ≤ g → Input i j ν n W g B (double i j ν R * (R/W)^ρ) := by
  obtain ⟨n₁,hn₁,h₁⟩ := Price.kernel_factor h hρ₀ hρ C₀
  obtain ⟨n₂,B,hB,_,h₂⟩ := Mixed.factor_mass h hρ₀ hρ C₀
  refine ⟨max n₁ n₂,B,hB,hn₁.trans (le_max_left _ _),fun n hn R hr hrec W hw hwr g hg => ?_⟩
  have hb := (Growth.profile h.state h.ne).double_pos R
  exact ⟨by positivity,hw,hB,h₁ n ((le_max_left _ _).trans hn) R hr hrec W (by exact_mod_cast hw)
    (by exact_mod_cast hwr) g hg,h₂ n ((le_max_right _ _).trans hn) R hr hrec W hw hwr⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Block
end
