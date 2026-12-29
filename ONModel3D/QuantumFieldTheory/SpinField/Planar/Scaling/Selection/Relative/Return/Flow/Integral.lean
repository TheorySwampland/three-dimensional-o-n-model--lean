module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Payment

/-! Integrate the signed prediction formula over the whole first
report. Retaining the precision integral also controls both
quadratic errors in the comparison with a second report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow

open MeasureTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open NonGaussian.Bridge.Prediction (coord coord_cont)
open Stress.Fixed.Construction.Posterior.Precision
open Scaling.Equator.Window.Bridge (Channel)
open Scaling.Equator.Window.Bridge.Channel (Data extend)

variable {I E K L : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype K] [Fintype L]
    (A : Channel I K) (B : Channel I L) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

local notation "SpinSpace" => (I → Spin 2)

def unit : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)

instance : IsProbabilityMeasure unit := ⟨by simp [unit,Real.volume_Ioc]⟩

def energy (F G : SpinSpace → ℝ) :=
  ∫ p, connected A g S F G p ∂(A.joint g S).toMeasure

def rate (F G : SpinSpace → ℝ) (t : ℝ) :=
  let P := A.join (B.scale (Real.sqrt t))
  ∑ i, (B.amp i)^2 * ∫ p, connected P g S (root B i) F p *
    connected P g S (root B i) G p ∂(P.joint g S).toMeasure

variable {F G : (I → Spin 2) → ℝ}

def density (F G : SpinSpace → ℝ) (i : L) (z : Data I K × ℝ) :=
  response (A.family g S z.1) (scale (B.test S z.1) z.2)
    (restored S F z.1) (restored S G z.1) (B.test S z.1 i)

theorem change_bounded (hf : Continuous F) (hg : Continuous G) (i : L) :
    Bounded (density A B g S F G i) := by
  obtain ⟨D,hD⟩ := B.test_bounded (K := K) S
  obtain ⟨X,hX⟩ := compact_bound hf
  obtain ⟨Y,hY⟩ := compact_bound hg
  have h := measurable_weighted (A.measurable_family g S)
    (A := B.test S) (fun p => B.scalar_cont S p.1) (restored_cont S hf)
    (restored_cont S hg) (B.measurable_test S) (restored_meas S hf) (restored_meas S hg)
    (W := fun _ => 1) measurable_const i
  simp only [one_mul] at h
  refine ⟨h,2 * (X*D) * (2*(Y*D)),fun z => ?_⟩
  exact response_bound (A.family g S z.1)
    (fun j => (signal_continuous (S := B.test S z.1) (B.scalar_cont S z.1.1) z.2 j).measurable)
    (X := restored S F z.1) (Y := restored S G z.1) (fun _ => hX _) (fun _ => hY _) (hD z.1 i)

theorem integrated (hf : Continuous F) (hg : Continuous G) :
    Integrable (rate A B g S F G) unit ∧
    (∫ t, rate A B g S F G t ∂unit) =
      energy A g S F G - energy (A.join B) g S F G := by
  let ρ := (A.joint g S).toMeasure
  let d := density A B g S F G
  let r (z : Data I K × ℝ) := ∑ i, d i z
  have h (i) : Bounded (d i) := change_bounded A B g S hf hg i
  have hr : Integrable r (ρ.prod unit) := (Bounded.sum Finset.univ h).integrable _
  have ht (t : ℝ) : (∫ p, r (p,t) ∂ρ) = rate A B g S F G t := by
    unfold r rate
    rw [integral_finsetSum _ (fun i _ => ((h i).comp measurable_prodMk_right).integrable _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    let U := B.scale (Real.sqrt t)
    let P := A.join U
    have hp := predict_integral A U g S
      ((connected_bounded P g S (root_cont B i) hf).mul (connected_bounded P g S (root_cont B i) hg))
    unfold d density
    simp_rw [contributions,integral_const_mul]
    exact congrArg ((B.amp i)^2 * ·) hp
  have hi := hr.integral_prod_right
  simp_rw [ht] at hi
  refine ⟨hi,?_⟩
  simp_rw [← ht]
  rw [← integral_prod_symm r hr,integral_prod r hr]
  have he := connected_bounded (A.join B) g S hf hg
  rw [energy,energy,← predict_integral A B g S he,← integral_sub
    ((connected_bounded A g S hf hg).integrable _) ((predict_bounded A B g S he).integrable _)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [← connected_prior,← residual,release _ (S := B.test S p) (B.scalar_cont S p.1)
    (restored_cont S hf p) (restored_cont S hg p),intervalIntegral.integral_of_le zero_le_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow
end
