module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Homotopy.Sample

/-! Use the subspace topology on regular readings. At fixed order,
convergence of the actual posteriors at each parameter gives convergence
of their velocities in the common observation Hilbert space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}

open Letter.Center

variable {e : Estimates hk} {ι : Type*}
    {w : ℕ → ℝ → Density ι e} {J : ℕ → Finset Site}
    {T : ℝ → (ι →₀ ℕ) → Module.End ℝ (regular hk)}

private theorem read_limit (hT : ∀ s, Approaches (fun n => w n s) J (T s))
    (f : regular hk) (d : ι →₀ ℕ) (s : ℝ) :
    Tendsto (fun n => read (w n s) (J n) f d) atTop (𝓝 (T s d f)) :=
  tendsto_subtype_rng.mpr (hT s d f)

theorem radial_limit (hT : ∀ s, Approaches (fun n => w n s) J (T s))
    (f : regular hk) (d : ι →₀ ℕ)
    (hw : ∀ n, Radial d.degree (fun s => read (w n s) (J n) f d)) :
    Radial d.degree (fun s => T s d f) :=
  Radial.limit hw (read_limit hT f d)

theorem velocity_limit (hT : ∀ s, Approaches (fun n => w n s) J (T s))
    (f : regular hk) (d : ι →₀ ℕ) (t : ℝ)
    (hw : ∀ n, Radial d.degree (fun s => read (w n s) (J n) f d)) :
    Tendsto (fun n => (velocity (fun s => read (w n s) (J n) f d) t).val)
      atTop (𝓝 (velocity (fun s => T s d f) t).val) := by
  exact tendsto_subtype_rng.mp (Radial.velocity_limit hw (read_limit hT f d) t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
