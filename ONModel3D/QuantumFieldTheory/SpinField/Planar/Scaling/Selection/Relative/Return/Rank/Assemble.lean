module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Fits
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Bounded

import Mathlib.Tactic.Ring

/-! A factorized term contributes one row to the space read by
the exterior record. The remaining mass bounds the row error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Filter Finset MeasureTheory StatisticalMechanics
open Recovery.Cell (information information_eq information_le measurable_local)
open Selection.Letter.Packet.Field.Plane.Vertex (ProbabilityRow predictedRow rowDistance)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open Mirror (finiteFace report)

local notation "Ω" => SpinConfiguration 2

variable {ι : Type} [Fintype ι]

theorem bounded_coordinates {S : Finset Site} {A : Ω → ι → ℝ}
    (hA : Measurable[information (S : Set Site)] A) (hp : ∀ σ, ProbabilityRow (A σ)) :
    ∀ i, Bounded (fun σ => A σ i) ∧ DependsOn (fun σ => A σ i) (S : Set Site) := by
  intro i
  have hm : Measurable[information (S : Set Site)] (fun σ => A σ i) :=
    (measurable_pi_apply i).comp hA
  refine ⟨⟨hm.mono (information_le _) le_rfl,1,fun σ => ?_⟩,?_⟩
  · rw [abs_of_nonneg ((hp σ).1 i),← (hp σ).2]
    exact single_le_sum (fun j _ => (hp σ).1 j) (mem_univ i)
  · apply CenterPlane.dependsOn_of_observed
    rwa [← information_eq]

theorem assemble {ν : ProbabilityMeasure Ω} {k m h : ℕ} {p : Site} {Y : Ω → ι → ℝ}
    {r : Ω → ℝ} {f : Fin k → Ω → ℝ} {E : ℝ}
    (hY : ∀ i, Bounded (fun σ => Y σ i)) (hp : ∀ σ, ProbabilityRow (Y σ))
    (hr : Bounded r) (hf : ∀ j, Bounded (f j))
    (hs : ∀ σ, 1-r σ = ∑ j, f j σ)
    (he : (∫ σ, |r σ| ∂ν.toMeasure) ≤ E)
    (hfact : ∀ j, ∃ (u : Ω → ℝ) (v : ι → Ω → ℝ), Bounded u ∧ (∀ i, Bounded (v i)) ∧
      (∀ i, DependsOn (v i) (Return.record p h (box m) : Set Site)) ∧
      ∀ i, ν.toMeasure[(fun σ => f j σ * Y σ i) | finiteFace m] =ᵐ[ν.toMeasure] fun σ => u σ * v i σ) :
    let ρ := predictedRow ν.toMeasure (finiteFace m) Y
    ∃ (W : Ω → Fin k → ι → ℝ) (α : Ω → Fin k → ℝ),
      Measurable[report p h m] W ∧
      (∀ j, Integrable (fun σ => α σ j) ν.toMeasure) ∧
      (∀ j i, Integrable (fun σ => α σ j * W σ j i) ν.toMeasure) ∧
      (∫ σ, rowDistance (ρ σ) (fun i => ∑ j, α σ j * W σ j i) ∂ν.toMeasure) ≤ E := by
  choose u v hu hv hd hce using hfact
  let μ := ν.toMeasure
  let W (σ : Ω) (j : Fin k) (i : ι) := v j i σ
  let α (σ : Ω) (j : Fin k) := u j σ
  have hW : Measurable[report p h m] W := by
    refine @Measurable.of_eval Ω (Fin k) (fun _ => ι → ℝ) (report p h m) _ W fun j => ?_
    refine @Measurable.of_eval Ω ι (fun _ => ℝ) (report p h m) _ (fun σ => W σ j) fun i => ?_
    exact measurable_local (hv j i).meas (hd j i)
  refine ⟨W,α,hW,fun j => (hu j).integrable μ,fun j i => ((hu j).mul (hv j i)).integrable μ,?_⟩
  let b (σ : Ω) (i : ι) := ∑ j, α σ j * W σ j i
  let R (i : ι) (σ : Ω) := r σ*Y σ i
  let F (i : ι) (j : Fin k) (σ : Ω) := f j σ*Y σ i
  have hR (i : ι) : Integrable (R i) μ := (hr.mul (hY i)).integrable μ
  have hF (i : ι) (j : Fin k) : Integrable (F i j) μ := ((hf j).mul (hY i)).integrable μ
  have hYsum (i : ι) : (fun σ => Y σ i) = R i + ∑ j, F i j := by
    funext σ
    simp only [Pi.add_apply,Finset.sum_apply,R,F,← sum_mul,← hs]
    ring
  have hE (i : ι) : (fun σ => predictedRow μ (finiteFace m) Y σ i-b σ i) =ᵐ[μ]
      μ[R i | finiteFace m] := by
    have hAdd : μ[(fun σ => Y σ i) | finiteFace m] =ᵐ[μ]
        μ[R i | finiteFace m] + μ[(∑ j, F i j) | finiteFace m] := by
      rw [hYsum i]
      exact condExp_add (hR i) (integrable_finsetSum' _ fun j _ => hF i j) _
    have hSum := condExp_finsetSum (s := (univ : Finset (Fin k)))
      (f := F i) (fun j _ => hF i j) (finiteFace m)
    filter_upwards [hAdd,hSum,ae_all_iff.mpr (fun j => hce j i)] with σ hAσ hSσ hfσ
    have hterm (j : Fin k) : μ[F i j | finiteFace m] σ = α σ j*W σ j i := hfσ j
    change μ[(fun ω => Y ω i) | finiteFace m] σ - b σ i = μ[R i | finiteFace m] σ
    rw [hAσ,Pi.add_apply,hSσ,Finset.sum_apply]
    simp only [hterm,b,add_sub_cancel_right]
  have hLoss := row_loss (ν := ν) (m := m) (Y := Y) (b := b) (r := r) hp
    (fun i => (hr.mul (hY i)).integrable ν.toMeasure) (fun i => hE i)
  exact hLoss.trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
