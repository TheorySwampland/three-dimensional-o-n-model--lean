module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Extract

/-! After centering, a finite physical subtable is exactly the
rooted response evaluated on the translated spin configuration.
The spectator can be any observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian MeasureTheory QFTInfra.Foundation Stress.Fixed.Construction
open Stress Stress.Fixed
open Mesh Response
open Response.Root (Weight displacement localTable entry)
open Chain.Detector (joint)

variable {ν : Grid.Law} {h : ℝ}

def fullWeights (P : Grid.Plan) (e : P.Ω → Point 2) (h : ℝ) (o : Point 2)
    (A : Potential) (t : P.Ω) : Weight P.I :=
  exactWeight A (P.data t) h o (e t)

def localPair (ν : Grid.Law) (W : Grid.Window) (H : Grid.Marks) (k n : ℕ) (h M : ℝ)
    (A : Potential) (a : Site) (X : Observable) : Grid.Net.Public H → ℝ :=
  let P := Grid.Net.plan W ν H k (n*h) M
  entry P ν M (fullWeights P (displacement H n) h (position (mesh n) a) A) a X

theorem site (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (k n : ℕ) (hh : 0 < h) (M : ℝ)
    (a : Site) (t : Grid.Net.Public H) (A : Potential) (σ : SpinConfiguration 2) :
    let P := Grid.Net.plan W ν H k (n*h) M
    Grid.centered ν (Probe.mean (report ν (localTable ν W H k n h M a t) A (h*M))) σ =
    Grid.centered ν (Response.Root.root ν M
      (fullWeights P (displacement H n) h (position (mesh n) a) A t) (P.data t))
        (Posterior.shift a σ) :=
  centered_place hν _ a hh M _ _ A σ

theorem site_integral (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (k n : ℕ) (hh : 0 < h) (M : ℝ)
    (a : Site) (t : Grid.Net.Public H) (A : Potential) (X : Observable) :
    (∫ σ, Grid.centered ν (Probe.mean (report ν (localTable ν W H k n h M a t) A (h*M))) σ *
      X σ ∂ν.toMeasure) = localPair ν W H k n h M A a X t :=
  integral_congr_ae (.of_forall fun σ => congrArg (· * X σ) (site hν W H k n hh M a t A σ))

theorem local_two (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) {k n : ℕ} (hk : 4 ≤ (k:ℝ))
    (hh : 0 < h) (hℓ : 4 ≤ n * h) (M : ℝ)
    (a : Site) (t : Grid.Net.Public H) (A : Potential) :
    MemLp (report ν (localTable ν W H k n h M a t) A (h*M)) 2
      (joint ν (Grid.Net.Index k M)).toMeasure :=
  report_two hν _ a hh M _ _ A
    (Response.Root.strain_two (Grid.Net.regular_table W H hν hk hℓ M t) (Signal.rate_pos _)
      ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)) _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
end
