module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Decoder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Window.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Channel.Transfer
import Mathlib.Tactic.Linarith

/-! A letter table with an accurate reconstruction on every tile
inherits the local prediction of the Gaussian table. The experiment and
the reconstruction may be different on every tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Channel (Decoder)
open Recovery.Letter.Window (Near identify)
open Recovery.Letter.Change (free factor)
open Recovery.Layer.Band (domain)

variable {A E I K : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [Fintype I] [Fintype K] {π : Measure E} [IsProbabilityMeasure π]
    {c v : Site} {L n : ℕ}

/-- The signals of all tiles near v, each with its own public variable. -/
def joint (ι : K ≃ Near × I) (T : Near → E → I × Fin 2 → Observable) (e : Near → E)
    (k : K × Fin 2) : Observable := T (ι k.1).1 (e (ι k.1).1) ((ι k.1).2,k.2)

variable (P : Sensor A c L) (ι : K ≃ Near × I) (T : Near → E → I × Fin 2 → Observable)
    (D : Near → Decoder A (E × (I × Fin 2 → ℝ)) (π.prod volume))

omit [Fintype I] [Fintype K] in
theorem joint_measurable {T : Near → E → I × Fin 2 → Observable}
    (hm : ∀ b k, Measurable fun p : E × SpinConfiguration 2 => T b p.1 k p.2) (e : Near → E)
    (k : K × Fin 2) : Measurable (joint ι T e k) :=
  (hm (ι k.1).1 ((ι k.1).2,k.2)).comp measurable_prodMk_left

theorem tile_average (hm : ∀ b k, Measurable fun p : E × SpinConfiguration 2 => T b p.1 k p.2)
    (ht : ∀ b e k, Block.Local L (T b e k)) {ξ : ℝ} {δ : Near → ℝ} (hn : 4 ≤ n)
    (hv : v ∈ domain n) (hξ : 0 ≤ ξ)
    (hg : ∀ J ∈ Block.pinsets v, (∫ e, Block.meanGap c L (joint ι T e) (joint_measurable ι hm e) v J
      ∂Measure.pi fun _ : Near => π) ≤ ξ)
    (hi : ∀ b, Integrable (fun σ => loss (D b) (P.read σ (v+b.val)) fun e k => T b e k σ)
      (free c L v).toMeasure)
    (hd : ∀ b, (∫ σ, loss (D b) (P.read σ (v+b.val)) (fun e k => T b e k σ)
      ∂(free c L v).toMeasure) ≤ δ b) :
    (∫ σ, P.average n v σ ∂(free c L v).toMeasure) ≤ Block.pinCost * ξ + factor * ∑ b, δ b := by
  have hj (k : K × Fin 2) :
      Measurable fun p : (Near → E) × SpinConfiguration 2 => joint ι T p.1 k p.2 :=
    (hm (ι k.1).1 ((ι k.1).2,k.2)).comp
      (f := fun p : (Near → E) × SpinConfiguration 2 => (p.1 (ι k.1).1,p.2))
      (((measurable_pi_apply (ι k.1).1).comp measurable_fst).prodMk measurable_snd)
  refine Recovery.Letter.Channel.estimate P (joint ι T) (joint_measurable ι hm) hj
    (fun e k => ht _ _ _) (power D (identify hn hv) ι) hξ hg ?_
  have hp (σ : SpinConfiguration 2) :
      (∫ p, Recovery.Letter.Channel.residual P (joint ι T) (power D (identify hn hv) ι) p σ
        ∂(Measure.pi fun _ : Near => π).prod volume) ≤
          ∑ b, loss (D b) (P.read σ (v+b.val)) fun e k => T b e k σ :=
    power_loss D (identify hn hv) ι (fun j => P.read σ j.val.val)
      (F := fun b e k => T b e k σ) fun b =>
        Measurable.of_eval fun k => (hm b k).comp measurable_prodMk_right
  calc
    _ ≤ ∫ σ, ∑ b, loss (D b) (P.read σ (v+b.val)) (fun e k => T b e k σ)
        ∂(free c L v).toMeasure :=
      integral_mono_of_nonneg (.of_forall fun σ => integral_nonneg fun p => abs_nonneg _)
        (integrable_finsetSum _ fun b _ => hi b) (.of_forall hp)
    _ = ∑ b, ∫ σ, loss (D b) (P.read σ (v+b.val)) (fun e k => T b e k σ)
        ∂(free c L v).toMeasure := integral_finsetSum _ fun b _ => hi b
    _ ≤ ∑ b, δ b := Finset.sum_le_sum fun b _ => hd b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw
end
