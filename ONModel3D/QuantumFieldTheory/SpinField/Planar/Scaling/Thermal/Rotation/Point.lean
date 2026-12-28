module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Point.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.SmoothedLimit

/-! The real first-component field uses half of the dot-product
kernel, both at moving lattice representatives and under smoothing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open OrderedPhase OrderedPhase.Rotation Decay.Flat
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt shiftProbe)
open FirstZero.Ball (RealWord)
open scoped Topology

variable {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2} {X : Point 2} {x : ℕ → Site}

private theorem row_point (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P) (hX : X ≠ 0)
    (hx : Tendsto (fun i => Stress.position (mesh (u i)) (x i)) atTop (𝓝 X)) :
    Tendsto (fun i => (varianceUnit _ (input (b i)).positive.twoPoint_nonneg (mesh (u i))).val ^ 2 *
      spinTwoPoint (XY.freeState (b i)) (x i)) atTop (𝓝 (Reheat.kernel P X)) ∧
    ∀ (r : ℕ → ℝ) (f : ℕ → Fin 2 → RealTest), Tendsto r atTop (𝓝 0) →
      (∀ j i, IsUnitBumpAt (f j i) (![0, X] i) (r j)) →
      Tendsto (fun j => RealWord P (fun _ => 0) (f j)) atTop (𝓝 (Reheat.kernel P X / 2)) := by
  let S : LatticeFamily := latticeField (fun _ => ⟨1, zero_lt_one⟩)
  let z (i : ℕ) := varianceUnit _ (input (b i)).positive.twoPoint_nonneg
  have hS : IsRawField S := isLatticeField _
  have he (i : ℕ) : law (XY.freeState (b i)) S (z i) (mesh (u i)) = row (b i) (u i) := by
    unfold row
    rw [← (lattice_scaled hS (z i)).eq_latticeField]
    rfl
  have hb : Reheat.BoxBound (fun i => XY.freeState (b i)) (fun i => mesh (u i)) z 1 :=
    Eventually.of_forall fun i => ⟨input (b i), by rw [one_mul]⟩
  have ht : HasFieldLimit atTop (fun i => law (XY.freeState (b i)) S (z i) (mesh (u i))) P := by
    simp_rw [he]
    exact hl
  exact Reheat.moving_limit hS (mesh_vanishing hu) zero_lt_one hb ht hX hx

theorem point_limit (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P) (hX : X ≠ 0)
    (hx : Tendsto (fun i => Stress.position (mesh (u i)) (x i)) atTop (𝓝 X)) :
    Tendsto (fun i => (varianceUnit _ (input (b i)).positive.twoPoint_nonneg (mesh (u i))).val ^ 2 *
      spinTwoPoint (XY.freeState (b i)) (x i)) atTop (𝓝 (Reheat.kernel P X)) :=
  (row_point hu hl hX hx).1

theorem InWindow.smoothed_limit {D : ℝ} (h : InWindow D P) {r : ℕ → ℝ}
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop (𝓝 0)) (hX : X ≠ 0) :
    Tendsto (fun j => smoothed (fieldPair P first) (r j) (hr j) X)
      atTop (𝓝 (Reheat.kernel P X / 2)) := by
  obtain ⟨b, u, hu, _, hl⟩ := h
  have hx := (Collision.tendsto_rounded X).comp
    (NonGaussian.Ratio.tendsto_atBot_of_vanishing (mesh_vanishing hu))
  let f (j : ℕ) := cubicBump (r j) (hr j)
  let g (j : ℕ) := ![f j, shiftProbe X (f j)]
  have hf (j : ℕ) (i : Fin 2) : IsUnitBumpAt (g j i) (![0,X] i) (r j) := by
    have hb := isUnitBumpAt_cubicBump (r j) (hr j)
    fin_cases i
    · exact hb
    · simpa only [zero_add] using! hb.shift X
  have hh := (row_point (x := fun i => Collision.cell (mesh (u i)) X) hu hl hX hx).2 r g ht hf
  refine hh.congr fun j => ?_
  simp only [RealWord, mixedMoment, Fin.prod_univ_two, g, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
