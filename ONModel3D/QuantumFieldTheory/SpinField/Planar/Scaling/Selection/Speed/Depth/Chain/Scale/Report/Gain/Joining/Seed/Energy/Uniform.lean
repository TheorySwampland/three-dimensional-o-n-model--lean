module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Sequence
import Mathlib.Tactic.Positivity

/-! Take a common height for screening, clipping and moment prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
open Filter
open Real (exp)
open Finset
variable {A ι : Type} [Fintype A] {Y : ι → Type} [∀ i, MeasurableSpace (Y i)]
    {l : Filter ι} {e : ∀ i, Experiment A (Y i)}
    {k : ℕ} {D d H C a : ℝ}

def ceiling (k : ℕ) (a D C : ℝ) :=
  max 1 (max C (max D ((D*(1-exp (-a))⁻¹)^k)))

theorem Steps.estimates (h : Steps l e (k+1) a D) (ha : 0 < a) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (ha' : d*k ≤ a) (hd : d*(k+1:ℕ) ≤ H)
    (hs : ∀ v r, ∀ᶠ i in l,
      Barrier (e i).μ.toMeasure (Seed.read (e i).report v (r+1))
        ((e i).law v (r+1)) drop ((e i).energy v r) (C*exp (-(H*r)))) :
    Estimates l e k d (ceiling (k+1) a D C) := by
  have h₁ : C ≤ ceiling (k+1) a D C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : D ≤ ceiling (k+1) a D C :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h₃ : (D*(1-exp (-a))⁻¹)^(k+1) ≤ ceiling (k+1) a D C :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  intro v r
  filter_upwards [h.bounded (by omega) ha hD v r,h.bounded (by omega) ha hD v (r+1),
    h v r,hs v r] with i h₀ h₀' hu hv
  refine ⟨h₀.trans h₃,h₀'.trans h₃,(mean_change _ _ _ (by omega : 1 ≤ k+1)).trans (hu.trans ?_),?_⟩
  · exact mul_le_mul h₂
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg _))))
      (Real.exp_pos _).le (hD.trans h₂)
  intro g hg M hM ht
  exact (hv g hg M hM ht).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)))) (Real.exp_pos _).le (hC.trans h₁))
    (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
