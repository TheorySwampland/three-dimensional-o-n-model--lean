module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.History
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Coordinates

/-! Full-measure positivity of all radii in both angular parameterizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection

open Finset MeasureTheory PhaseDiagram
open Four.Stream (Graph Frame History Profile Center Branch frames radial)
open LeeYang (prior)
open scoped ENNReal

open QuantumFieldTheory.SpinField.Critical.Charge (ae_coord_ne_zero)

instance frames_sigmaFinite (N : ℕ+) (V E : Type) [Fintype V] [Fintype E] (m : ℕ) :
    SigmaFinite (frames N V E m) := by
  unfold frames
  let := Measure.prod.instSigmaFinite (μ := prior V N)
    (ν := Measure.pi fun _ : Center E => Normal.radial)
  infer_instance

instance radial_sigmaFinite (N : ℕ+) (V E : Type) [Fintype V] [Fintype E] :
    SigmaFinite (radial N V E) := by
  unfold radial
  let := Measure.prod.instSigmaFinite (μ := prior V N)
    (ν := Measure.pi fun _ : Center E => Normal.radial)
  infer_instance

theorem ae_radii (I : Type) [Fintype I] :
    ∀ᵐ r ∂Measure.pi (fun _ : I => Normal.radial), ∀ i, 0 < r i :=
  ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : I => Normal.radial) i).ae Normal.radial_pos

theorem ae_supported (N : ℕ+) (V E : Type) [Fintype V] [Fintype E] (m : ℕ) :
    ∀ᵐ r ∂frames N V E m, Stream.Supported r := by
  have h : ∀ᵐ T ∂Measure.pi (fun _ : Branch E => Polar.radii m), ∀ i j, 0 < T i j :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
      (fun _ : Branch E => Polar.radii m) i).ae (Polar.radii_pos m)
  exact (Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_snd.ae (ae_radii (Center E)))).and
    (Measure.quasiMeasurePreserving_snd.ae h)

theorem ae_positive (N : ℕ+) (V E : Type) [Fintype V] [Fintype E] :
    ∀ᵐ r ∂radial N V E, Stream.Positive r :=
  (Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_snd.ae (ae_radii (Center E)))).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_radii (Branch E)))

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]

omit [Fintype E] in
theorem ae_A (G : Graph N V E) :
    ∀ᵐ σ ∂prior V N, ∀ i l, 0 < ‖G.A σ i l‖ := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun l => ?_
  have he := Measure.quasiMeasurePreserving_eval (fun _ : V => sphereLaw N) i
  cases l with
  | false => exact (he.ae (ae_coord_ne_zero G.axes.cd)).mono fun _ h => norm_pos_iff.mpr h
  | true => exact (he.ae (ae_coord_ne_zero G.axes.ab)).mono fun _ h => norm_pos_iff.mpr h

theorem ae_A_reference (G : Graph N V E) :
    ∀ᵐ q ∂Stream.reference N V E, ∀ i l, 0 < ‖G.A q.1 i l‖ :=
  Measure.quasiMeasurePreserving_fst.ae (ae_A G)

theorem ae_A_frame (G : Graph N V E) (m : ℕ) :
    ∀ᵐ r ∂frames N V E m, ∀ i l, 0 < ‖G.A r.1.1 i l‖ :=
  Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (ae_A G))

theorem ae_A_profile (G : Graph N V E) :
    ∀ᵐ r ∂radial N V E, ∀ i l, 0 < ‖G.A r.1.1 i l‖ :=
  Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (ae_A G))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection
end
