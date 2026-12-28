module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Information

/-! # Information budget for one row of a varying report

The two arrays use the same physical height field. The erased row is
specified by an equivalence and the surviving signals agree at every
height. There is no equality assumption on the velocities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open scoped ENNReal

open Minimum Chain.Table

/-- Signals and velocities as functions of the complete grid of heights. -/
structure Family (I : Type) where
  signal : Profile → I × Fin 2 → Observable
  velocity : Profile → I → Axis → Fin 2 → Observable
  measurable_signal : ∀ i, Measurable fun p : Profile × SpinConfiguration 2 => signal p.1 i p.2
  measurable_velocity :
    ∀ i b j, Measurable fun p : Profile × SpinConfiguration 2 => velocity p.1 i b j p.2

variable {I K : Type} [Fintype I] [Fintype K]

omit [Fintype I] in
theorem Family.signal_measurable (X : Family I) (x : Profile) (i : I × Fin 2) :
    Measurable (X.signal x i) :=
  (X.measurable_signal i).comp measurable_prodMk_left

omit [Fintype I] in
theorem Family.velocity_measurable (X : Family I) (x : Profile) (i : I) (b : Axis) (j : Fin 2) :
    Measurable (X.velocity x i b j) :=
  (X.measurable_velocity i b j).comp measurable_prodMk_left

def loss (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (X : Family I) (Y : Family K) (j : K) (b : Axis) (x : Profile) : ℝ≥0∞ :=
  information ν r e (X.signal_measurable x) (X.velocity_measurable x)
    (Y.signal_measurable x) (Y.velocity_measurable x) j b

def distance (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (X : Family I) (Y : Family K) (x : Profile) : K → Axis → ℝ :=
  changeDistance ν r e (X.signal x) (X.velocity x) (Y.signal x) (Y.velocity x)

/-- The selected groups may be different for each sensor. The initial data
in each group consist of the pivot, the differences and all outside heights. -/
def Budget (k : ℕ) (D : ℝ) (F : Profile → ℝ≥0∞) (d : ℝ) : Prop :=
  ∃ (L : List (Finset Site)) (R : ℕ) (B : ℝ≥0∞),
    (∀ V ∈ L, V.Nonempty) ∧
    (∀ V ∈ L, ∃ z, ∀ i ∈ V, ‖point k D i-z‖ ≤ (R : ℝ)) ∧
    (∀ w ∈ Root.cell, DoseBound B (L.map (selected k D w))
      (fun a => F (fun i => observe a (point k D i - w)))) ∧
    price R ^ L.length * B ≤ ENNReal.ofReal (d^2)

theorem Budget.mono {k : ℕ} {D d : ℝ} {F G : Profile → ℝ≥0∞}
    (hg : Budget k D G d) (h : ∀ x, F x ≤ G x) : Budget k D F d := by
  obtain ⟨L,R,B,hL,hR,hb,hp⟩ := hg
  exact ⟨L,R,B,hL,hR,fun w hw => dose_mono (fun _ => h _) (hb w hw),hp⟩

theorem distance_test (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (X : Family I) (Y : Family K) (j : K) (b : Axis) :
    Gap.Report.Test (fun x => distance ν r e X Y x j b) 2 :=
  change_test ν r e X.measurable_signal X.measurable_velocity
    Y.measurable_signal Y.measurable_velocity j b

theorem distance_mean (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (X : Family I) (Y : Family K) (j : K) (b : Axis)
    (he : ∀ x c, X.signal x (e (some j),c) = Y.signal x (j,c))
    {k : ℕ} {D d : ℝ} (hd : 0 ≤ d)
    (h : Budget k D (loss ν r e X Y j b) d) :
    (∫ ω, distance ν r e X Y (level k D ω) j b ∂law.toMeasure) ≤ d := by
  obtain ⟨L,R,B,hL,hR,hb,hp⟩ := h
  apply mean_le hd
  refine (mean_square k D hL hR (distance_test ν r e X Y j b) ?_ hb).trans hp
  exact fun x => square_change_le ν r e (X.signal_measurable x) (X.velocity_measurable x)
    (Y.signal_measurable x) (Y.velocity_measurable x) j b (he x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance
end
