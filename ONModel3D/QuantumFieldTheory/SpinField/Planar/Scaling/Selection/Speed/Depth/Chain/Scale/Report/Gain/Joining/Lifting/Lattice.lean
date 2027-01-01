module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Permanent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Observe

/-! The physical observation of every finite adjusted column equals
that of its seed. The observation of the sum of increments therefore
vanishes, with the same exterior calibration throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice

open Filter Finset MeasureTheory Reference Carrier
open Critical NonGaussian
open Meet.Reading (Hilbert)
open Selection.Letter.Packet.Field (Model)
open Selection.Letter.Packet.Field.Low (Observation Outer)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open LocalTest (regular)
open Carrier.Spin.Signal (SeriesBounds Observes symmetricSubspace advance_symmetric series_symmetric)
open scoped Classical Topology

variable {A F : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ}
    {v : Model Q Δ m A} {w : space Q Δ}

theorem base (v : Model Q Δ m A) : Spectrum.Base v.U.letter v.K v.q where
  homogeneous := v.homogeneous
  strict := Contact.model_positive v
  interior := v.interior
  fixed := v.fixed
  symmetric g := by rw [← v.sites g]; exact v.U.law g
  respects g := by rw [← v.sites g]; exact v.U.rule g

variable {f : Frame (base v) F} {V : Hilbert v.q} {z : F} {o : Observation v d w}

/-- At the physical point, every nonzero coordinate is seen by at
least one low eigenvector. This only tests the finite seed map. -/
def Eigen (f : Frame (base v) F) : Prop :=
  ∀ z, ‖z‖ = 1 → ∃ d ≤ (3:ℝ), ∃ w ∈ fixedEigen v.system v.orthogonal d,
    ∃ (o : Observation v d w) (r : F → ℝ), r z ≠ 0 ∧
      (∀ y, Observes o (f.seed y) (r y)) ∧
      (∀ y, r (f.shift y) = Observation.factor m d * r y)

theorem step_column (f : Frame (base v) F) (z : F) (n : ℕ) :
    f.column z (n+1) = (base v).step (f.column (f.shift.symm z) n) := by
  rw [Frame.column,pow_succ' (base v).step,mul_apply_eq_comp,pow_succ,mul_apply_eq_comp]
  rfl

theorem column_symmetric (hs : ∀ z, f.seed z ∈ symmetricSubspace v) (z : F) (n : ℕ) :
    f.column z n ∈ symmetricSubspace v := by
  induction n generalizing z with
  | zero => rw [f.column_zero]; exact hs z
  | succ n ih =>
    rw [step_column]
    exact advance_symmetric v (ih (f.shift.symm z))

theorem fixed_read (hw : Lowest w) {r : F → ℝ} (hr : ∀ y, Observes o (f.seed y) (r y))
    (ha : ∀ y, r (f.shift y) = Observation.factor m d * r y) (z : F) (n : ℕ) :
    Observes o (f.column z n) (r z) := by
  induction n generalizing z with
  | zero => rw [f.column_zero]; exact hr z
  | succ n ih =>
    rw [step_column]
    have ht := (ih (f.shift.symm z)).step hw
    rw [← ha,LinearEquiv.apply_symm_apply] at ht
    exact ht

theorem series_zero (h : f.Permanent) (hs : ∀ z, f.seed z ∈ symmetricSubspace v)
    (hw : Lowest w) {r : F → ℝ} (hr : ∀ y, Observes o (f.seed y) (r y))
    (ha : ∀ y, r (f.shift y) = Observation.factor m d * r y)
    (hv : Tendsto (f.column z) atTop (𝓝 V)) :
    ∃ X : regular v.fixed, X ∈ v.U.Sym v.fixed ∧ X.val = V-f.seed z ∧ o.read X = 0 := by
  have hd (n : ℕ) : Spectrum.delta (f.column z) n ∈ symmetricSubspace v :=
    (symmetricSubspace v).sub_mem (column_symmetric hs z (n+1)) (column_symmetric hs z n)
  have ht (n : ℕ) : Observes o (Spectrum.delta (f.column z) n) 0 := by
    simpa only [Spectrum.delta,sub_self] using
      (fixed_read hw hr ha z (n+1)).sub (fixed_read hw hr ha z n)
  obtain ⟨X,hX,hY⟩ := series_symmetric v (h.series z) hd
  change X.val = _ at hY
  refine ⟨X,hX,hY.trans (h.sum z hv),?_⟩
  have hu := Observes.series (x := fun _ => 0) ht (h.series z) X hY
  exact tendsto_nhds_unique hu (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice
end
