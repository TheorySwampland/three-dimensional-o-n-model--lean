module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Window.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Channel.Transfer

/-! Transfer the pinned Gaussian prediction tests to a true
finite letter experiment. The rounding cost is an explicit
function of the measured local window vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Window

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Quantize (Plan)
open Layer.Band (domain)
open Change (free)
local notation "Ω" => SpinConfiguration 2

variable {U E H I : Type} [MeasurableSpace U] [MeasurableSpace E]
    [MeasurableSpace H] {c v : Site} {L n : ℕ}
    (X : Window U c L) {F : U → E → I × Fin 2 → ℝ}
    (hF : Measurable (Function.uncurry F))

def profile (F : U → E → I × Fin 2 → ℝ) (u : Near → U) :=
  Plan.rows (fun b => F (u b))

include hF in
theorem profile_measurable (u : Near → U) : Measurable (profile F u) :=
  Plan.measurable_rows (F := fun b => F (u b)) fun _ => hF.comp measurable_prodMk_left

variable [Fintype I]

def Trial (π : Measure E) (hF : Measurable (Function.uncurry F)) (v : Site) (ξ : ℝ) : Prop :=
  ∀ J ∈ Block.pinsets v,
    (∫ e, Block.meanGap c L (X.panel F v e) (X.panel_measurable hF v e) v J
      ∂Measure.pi (fun _ : Near => π)) ≤ ξ

variable [DecidableEq I] [Fintype H] [MeasurableSingletonClass H]
    {π : Measure E} [IsProbabilityMeasure π] (P : Plan H π)

def loss (F : U → E → I × Fin 2 → ℝ) (u : Near → U) :=
  ((P.power Near).partition ((Near × I) × Fin 2)).loss (profile F u)

theorem residual_eq (hn : 4 ≤ n) (hv : v ∈ domain n) (σ : Ω) :
    (∫ p, Channel.residual (X.sensor P hF) (X.panel F v) (P.decoder (identify hn hv) I) p σ
      ∂(Measure.pi fun _ : Near => π).prod volume) = loss P F (X.localRead v σ) := by
  let G (j : ↥(Sensor.rows n v)) := F (X.read j.val.val σ)
  have hg (j) : Measurable (G j) := hF.comp measurable_prodMk_left
  exact P.loss_eq (identify hn hv) hg

omit [MeasurableSpace U] in
theorem loss_nonneg (F : U → E → I × Fin 2 → ℝ) (u : Near → U) :
    0 ≤ loss P F u := integral_nonneg fun _ => abs_nonneg _

include hF in
theorem loss_max (u : Near → U) : loss P F u ≤ 2 :=
  Quantize.Partition.loss_max _ (profile_measurable hF u)

theorem estimate {ξ δ : ℝ} (hn : 4 ≤ n) (hv : v ∈ domain n) (hξ : 0 ≤ ξ)
    (hg : X.Trial π hF v ξ)
    (hd : (∫ σ, loss P F (X.localRead v σ) ∂(free c L v).toMeasure) ≤ δ) :
    (∫ σ, (X.sensor P hF).average n v σ ∂(free c L v).toMeasure) ≤
      Block.pinCost * ξ + Change.factor * δ := by
  refine Channel.estimate (X.sensor P hF) (X.panel F v) (X.panel_measurable hF v)
    (X.panel_joint hF v) (X.panel_local F v) (P.decoder (identify hn hv) I) hξ hg ?_
  simp_rw [X.residual_eq hF P hn hv]
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Window
end
