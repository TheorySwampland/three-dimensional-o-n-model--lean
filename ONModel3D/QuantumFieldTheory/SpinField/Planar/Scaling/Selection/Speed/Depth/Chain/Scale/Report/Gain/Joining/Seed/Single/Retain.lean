module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Take a smaller exponent once. Products of arbitrary hit events
at the original radius are bounded by products on a separated
subfamily of their eightfold expansions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Frontier (Bounded reading bounded_reading reading_anti)
open Shield.Lattice (gain)
open Real (exp)

variable {T X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : T → Space} {g : T → X → ℝ} {r δ : ℝ} {I : Finset T}

theorem retain (hr : 0 < r) (he : 39304 ≤ r^(δ/2))
    (hg : ∀ i, Bounded (g i))
    (h : (I : Set T).Pairwise (Apart f r))
    (hb : ∀ S ⊆ I, (S : Set T).Pairwise (Apart f (8*r)) → I.card ≤ S.card * 39304 →
      Frontier.moment μ g S ≤ exp (-((r:ℝ)^δ/2)) ^ S.card) :
    Frontier.moment μ g I ≤ gain r (δ/2) ^ I.card := by
  obtain ⟨S,hs,hd,hc⟩ := thin hr h
  refine (integral_mono ((bounded_reading fun i _ => hg i).integrable μ)
    ((bounded_reading fun i _ => hg i).integrable μ) (reading_anti (fun i _ => hg i) hs)).trans
    ((hb S hs hd hc).trans ?_)
  rw [gain,← Real.exp_natCast_mul,← Real.exp_natCast_mul,Real.exp_le_exp]
  have hx : (I.card:ℝ) ≤ S.card * 39304 := by exact_mod_cast hc
  have hh := hx.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  have hu := mul_le_mul_of_nonneg_right hh (show 0 ≤ r^(δ/2) by positivity)
  rw [mul_assoc,← Real.rpow_add hr,add_halves] at hu
  linarith only [hu]

theorem large (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in Filter.atTop, 39304 ≤ r^(δ/2) :=
  (tendsto_rpow_atTop (half_pos hδ)).eventually (Filter.eventually_ge_atTop _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
