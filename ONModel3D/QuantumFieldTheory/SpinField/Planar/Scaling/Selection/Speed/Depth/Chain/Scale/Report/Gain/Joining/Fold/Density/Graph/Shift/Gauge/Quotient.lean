module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gauge.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Row

/-! The two local scalar readings vary on the same signed axis. Normalize them with the actual series denominator, while measuring the fixed reference quotient on the original table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gauge

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Move PowerSeries WordJet
open Track (State Through)
open scoped Classical Topology _root_.Ring Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {D H : ℤ → Family ℕ X ℝ} {P Q : Family ℕ X ℝ} {c d : ℝ}

local notation "Op" => (Unit → ℝ) →L[ℝ] Unit → ℝ

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → ℝ} {z : V} {q : Family ℕ X V}

theorem quotient (hw : PositiveScale l w) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 z))
    (h₀ : State l w v D P c) (h₁ : State l w v H Q d)
    (hp : Evaluates l w q f P) (hr : Evaluates l w q g Q)
    (hg : ContinuousAt g z) (he : g z = d) (hd : d ≠ 0) :
    ∃ (U : ℤ → Family ℕ X ℝ) (b : Family ℕ X ℝ), State l w v U b (c/d) ∧
      Evaluates l w q (fun x => f x / g x) b ∧
      ∀ᶠ s in l, ∀ (a : ℤ) (n : ℕ) (x : X) (F G : Direction),
        (∀ i ≤ n, D a s i (fun _ => x) = coeff i F) →
        (∀ i ≤ n, H a s i (fun _ => x) = coeff i G) →
        ∀ i ≤ n, U a s i (fun _ => x) = coeff i (F*G⁻¹) := by
  have hu := scalar_unit hd
  have hi : AnalyticAt ℝ _root_.Ring.inverse (scalar d) := by
    obtain ⟨u,hu'⟩ := hu
    exact hu' ▸ analyticAt_inverse u
  obtain ⟨a,ha⟩ := hi
  have hN := h₀.read hw scalar
  have hD := h₁.read hw scalar
  obtain ⟨hI,hT⟩ := hD.inverse hw hu ha
  have hU := (hN.chain hI).read hw (Flow.entry () ())
  rw [division _ hd] at hU
  refine ⟨_,_,hU,?_,?_⟩
  · have hL := eval_map scalar hr
    have hb := Evaluates.field ha hD.bounded hD.base hw.zero
    have hc := hL.bind hb hq ho hw.zero (scalar.continuous.continuousAt.comp hg)
      (by rw [he]; exact ha.analyticAt)
    have hm := eval_map (Flow.entry () ()) ((eval_map scalar hp).compose hc hw.zero)
    refine eval_congr hw.zero hq ho hm ?_
    filter_upwards [hg.eventually (eventually_ne_nhds (he.trans_ne hd))] with t ht
    exact division _ ht
  filter_upwards [hT] with s hs j n x F G hF hG i hi
  have h := through_ratio (through_scalar (D j) s n x F hF)
    (through_scalar (H j) s n x G hG) (hs j x).2
  rw [← Track.matrix_product] at h
  have hu' := h i hi () ()
  rw [Track.element] at hu'
  exact hu'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gauge
end
