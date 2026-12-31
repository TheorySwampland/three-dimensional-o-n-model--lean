module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Axis

/-! One axis window supplies the base report and every subsequent route
test for all subintervals inside the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter Finset MeasureTheory Reference Carrier
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (one grouped combine extent power)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m n L : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : Tier.Route B (Word B m)}
    {κ η : ℝ}

open Carrier.Spin.Drive (Spans)

variable {ι : Type} {l : Filter ℕ} {F : Filter ι} {a K : ι → ℕ}
    {p : ℕ → Letters B} {P : ∀ i, Sensor B 0 (Chain.radius m L i)}

theorem visits (h : Spans l F a K)
    (hr : ∀ᶠ i in l, Reported ν (p i) (P i) κ η)
    (hs : ∀ᶠ i in l, P (i+1) = Tier.coarse (grouped (P i) m) r.kernel ∧
      r.Valid (grouped (P i) m) η) :
    ∀ᶠ u in F, ∀ i n : ℕ, i+n ≤ 3*K u+1 →
      ValidRun ν r κ η n (p (a u+i)) (P (a u+i)) := by
  filter_upwards [h _ hr,h _ hs] with u hu hv
  intro i n hn
  have hc (j : ℕ) (hj : j ≤ n) :
      P (a u+i+j+1) = Tier.coarse (grouped (P (a u+i+j)) m) r.kernel ∧
        r.Valid (grouped (P (a u+i+j)) m) η := by
    rw [add_assoc (a u) i j]
    exact hv _ (by omega)
  refine valid_run (ℓ := fun j => Chain.radius m L (a u+i+j))
    (fun j => P (a u+i+j)) (hu i (by omega)) (fun _ => rfl) ?_
    (fun j hj => (hc j hj).2)
  intro j hj σ
  change (P (a u+i+j+1)).read σ = _
  rw [(hc j hj.le).1]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
