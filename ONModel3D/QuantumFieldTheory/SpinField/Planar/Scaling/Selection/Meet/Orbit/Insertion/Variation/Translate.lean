module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Potential
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Equivariance

/-! A cropped test occupies the translated box around its actual site.
Stationarity preserves the norm of each error on its own translated
row, including when the observation sites depend on the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Restart.Layer (shiftMap shiftMap_apply translate_norm translate_expand)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A}
    (hk : K.push q = q) (hh : Homogeneous q)

def moved (x : ℕ → Site) (f : regular hk) (n : ℕ) :=
  shiftMap hk hh (x n) f

theorem moved_moderate (x : ℕ → Site) (f : regular hk) :
    Moderate (moved hk hh x f) := by
  intro p hp
  simpa only [moved,moment,shiftMap_apply,translate_norm] using (Moderate.const f p hp)

theorem moved_close (x : ℕ → Site) (f : regular hk) {s : ℕ → ℕ} {D : ℕ}
    (hs : ∀ᶠ n in atTop, n ≤ D*(s n+1)) :
    Close (fun n => shiftMap hk hh (x n) (crop hk (s n) f)) (moved hk hh x f) := by
  intro p hp d
  simpa only [Pi.sub_apply,moved,← map_sub,moment,shiftMap_apply,translate_norm] using
    (crop_close hk f hs p hp d)

theorem moved_supported (x : Site) (s : ℕ) (f : regular hk) :
    Supported (move x (box s)) (shiftMap hk hh x (crop hk s f)) := by
  unfold Supported
  rw [shiftMap_apply]
  change (source hk).localize _ (Restart.Layer.translate hh x ((source hk).localize (box s) f.val)) =
    Restart.Layer.translate hh x ((source hk).localize (box s) f.val)
  rw [Sample.localize_apply (source hk) (box s),Sample.projection,translate_expand]
  exact (source hk).localize_expand (show move x (box s) ⊆ move x (box s) from le_rfl) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
