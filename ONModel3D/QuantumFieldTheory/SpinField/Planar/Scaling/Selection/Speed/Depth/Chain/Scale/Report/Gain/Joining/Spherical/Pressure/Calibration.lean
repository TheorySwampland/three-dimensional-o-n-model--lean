module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation

/-! The actual observations define a single tilt, shared by the
magnetic source and the cylinder tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

open Critical MeasureTheory
open Reference.Observation (Grid)

variable {I X : Type} [Fintype I] [MetricSpace X]
    {Q : FieldLaw 2} {p : Seminorm ℝ (SpinTest 2)}
    {M : SpinTest 2 → ℝ} {G : Source} {d A τ : ℝ}

variable (a : Schedule) (R : Mesh I X)

def Observed (Q : FieldLaw 2) (R : Mesh I X) (m : ℕ) (f : SpinTest 2) :=
  (R.grid m).polynomial Q (fun i j => R.a m i j + R.linear m i j f)

structure Aligned (a : Schedule) (R : Mesh I X) (Q : FieldLaw 2)
    (p : Seminorm ℝ (SpinTest 2)) (d : ℝ) (M : SpinTest 2 → ℝ) : Prop where
  lower : a.d₀ ≤ d
  continuous : Continuous p
  count : ∀ᶠ m in atTop, (R.count m:ℝ) ≤ a.N * (a.b^3)^m
  linear : ∀ᶠ m in atTop, ∀ f, p f ≤ 1 → ∀ i,
    (R.grid m).size (fun j => R.linear m i j f) ≤ a.D * a.u d ^ m
  comparison : ∀ᶠ m in atTop, ∀ f, p f ≤ 1 →
    a.Compared d m (Observed Q R m f) ((R.grid m).polynomial Q (R.a m)) (M f)

variable {a R}

def Aligned.calibration (h : Aligned a R Q p d M) :
    Tilt.Calibration (R.trial Q) p M := by
  have hN : a.N ≤ a.ceiling := (le_max_left _ _).trans (le_max_left _ _)
  have hD : a.D ≤ a.ceiling := (le_max_right _ _).trans (le_max_left _ _)
  refine Grid.calibration R.grid Q R.a R.linear R.small a.scale a.decay (a.gap h.lower)
    (a.volume.trans hN) h.continuous ?_ ?_ ?_ ?_
  · obtain ⟨m,hm⟩ := h.comparison.exists
    exact fun f hf => (hm f hf).1
  · filter_upwards [h.count] with m hm
    exact hm.trans (mul_le_mul_of_nonneg_right hN (pow_nonneg
      (pow_nonneg (zero_lt_one.trans a.scale).le _) _))
  · filter_upwards [h.linear] with m hm f hf i
    exact (hm f hf i).trans (mul_le_mul_of_nonneg_right hD
      (pow_nonneg (a.estimates h.lower).source _))
  · exact h.comparison.mono fun _ hm f hf => (hm f hf).2

theorem Aligned.ceiling (h : Aligned a R Q p d M) : h.calibration.C = a.ceiling := rfl

theorem Aligned.experiment (h : Aligned a R Q p d M)
    (hg : ∀ f, G f =ᶠ[𝓝 0] line M f) (hA : 0 ≤ A) (ht : 0 < τ)
    (he : R.Decay p A τ) : Experiment Q p a.ceiling G :=
  ⟨I,X,_,_,R,M,h.calibration,h.ceiling.le,hg,A,hA,τ,ht,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
