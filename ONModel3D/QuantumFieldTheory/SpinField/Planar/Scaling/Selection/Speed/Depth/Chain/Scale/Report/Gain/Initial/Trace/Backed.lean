module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Limit

/-! Successive report laws may be realized by sensors at fixed radii or approached by physical sensors with the same route. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open MeasureTheory StatisticalMechanics Reference Filter
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band.Tree (grouped)
open Carrier.Tier (Route coarse)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Each finite marginal at the two ends is taken along the same family of sensors. -/
structure Approximation (ν : ProbabilityMeasure Ω) (m : ℕ) (r : Route A (Word A m))
    (η : ℝ) (p q : Letters A) where
  I : Type
  f : Filter I
  live : f.NeBot
  L : I → ℕ
  P : ∀ i, Sensor A 0 (L i)
  valid : ∀ᶠ i in f, Repeated (L i) (P i).read ∧ r.Valid (grouped (P i) m) η
  source : ∀ S y, Tendsto (fun i => entries ((Carrier.reader (P i)).draw ν) S y)
    f (𝓝 (entries p S y))
  target : ∀ S y, Tendsto (fun i =>
    entries ((Carrier.reader (coarse (grouped (P i) m) r.kernel)).draw ν) S y)
      f (𝓝 (entries q S y))

/-- Only adjacent pairs need a simultaneous realization. -/
structure Backed (ν : ProbabilityMeasure Ω) (m : ℕ) (r : Route A (Word A m))
    (η κ : ℝ) (K : ℕ) (p : ℕ → Letters A) : Prop where
  homogeneous : ∀ i ≤ K, Homogeneous (p i)
  lower : ∀ i ≤ K, Lower (p i) κ
  approx : ∀ i < K, Nonempty (Approximation ν m r η (p i) (p (i+1)))

variable {ν : ProbabilityMeasure Ω} {m L K k j : ℕ} {r : Route A (Word A m)}
    {η κ : ℝ} {p : ℕ → Letters A}

theorem Backed.interval (h : Backed ν m r η κ K p) (hj : j + k ≤ K) :
    Backed ν m r η κ k (fun i => p (j+i)) where
  homogeneous i hi := h.homogeneous _ (by omega)
  lower i hi := h.lower _ (by omega)
  approx i hi := h.approx (j+i) (by omega)

/-- A physical pair is its own constant approximating family. -/
def exactPair (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L) (hr : Repeated L P.read)
    (hv : r.Valid (grouped P m) η) :
    Approximation ν m r η ((Carrier.reader P).draw ν)
      ((Carrier.reader (coarse (grouped P m) r.kernel)).draw ν) where
  I := Unit
  f := pure ()
  live := inferInstance
  L _ := L
  P _ := P
  valid := Eventually.of_forall fun _ => ⟨hr,hv⟩
  source _ _ := tendsto_const_nhds
  target _ _ := tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
