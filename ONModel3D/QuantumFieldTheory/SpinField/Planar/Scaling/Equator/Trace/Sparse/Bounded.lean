module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall

/-! # Uniform decay for arbitrary bounded shrinking spin stencils -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

open Stress.Fixed (prediction prediction_nonneg)
open Prediction (turn turn_support turn_bounded turn_prediction turn_integral)
open Stress.Fixed.Construction.Mesh.Grid (centered)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

open Prediction (Shrinks)
open Stress.Fixed.Construction (freeCube prediction_le_integral)

variable {T : ℕ → Stencil} {R r : ℕ → ℕ} {B M : ℝ}

theorem prediction_upper (hx : IsBoundedObservable X) (hk : 1 ≤ k)
    (h : ∀ σ, |X σ| ≤ M) : prediction X k ≤ M := by
  have hi := hx.integrable (freeCube k)
  have hm := integral_mono hi.abs (integrable_const M) h
  exact (prediction_le_integral hk hx.1 hi).trans (by simpa using hm)

theorem bounded_prediction (hν : IsFreeBoundaryState betaChi ν)
    (hr : Shrinks r (fun n => n+1))
    (hs : ∀ᶠ n in atTop, 1 ≤ r n ∧ (T n).base ≤ r n ∧ (T n).region ⊆ box (r n))
    (hR : ∀ᶠ n in atTop, (R n:ℝ) ≤ B * (n+1))
    (hm : ∀ i, ∀ᶠ n in atTop, prediction ((T n).value i 1) (r n) ≤ M) :
    Tendsto (Mirror.reading (mirrors T R ν)) atTop (𝓝 0) := by
  refine heat_vanishes hν ?_ (fun i =>
    small_charge hr (hs.mono fun _ h => h.2.1) hR (hm i))
  filter_upwards [hs,shrinks_gap hr 18] with n hn he
  exact ⟨hn.1,he,hn.2⟩

/-- No common regularity or finite alphabet is required for the
spin tensors. Support and a pointwise amplitude bound suffice. -/
theorem bounded (hν : IsFreeBoundaryState betaChi ν)
    (hr : Shrinks r (fun n => n+1))
    (hs : ∀ᶠ n in atTop, 1 ≤ r n ∧ (T n).base ≤ r n ∧ (T n).region ⊆ box (r n))
    (hR : ∀ᶠ n in atTop, (R n:ℝ) ≤ B * (n+1))
    (hm : ∀ᶠ n in atTop, ∀ i σ, |(T n).value i 1 σ| ≤ M) :
    Tendsto (Mirror.reading (mirrors T R ν)) atTop (𝓝 0) := by
  apply bounded_prediction (M := M) hν hr hs hR
  intro i
  filter_upwards [hm,hs] with n h hn
  exact prediction_upper (.of_continuous ((T n).value i 1).continuous) hn.1 (h i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
