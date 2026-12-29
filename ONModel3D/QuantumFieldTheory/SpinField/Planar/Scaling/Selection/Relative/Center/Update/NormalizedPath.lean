module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.PathFlow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.MissingOrigin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.InitialFlat

/-! At the start of the homotopy the root weight and the missing-site posterior agree in all orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series
open Letter.Center Meet.Reading.Orbit.Insertion Meet.Reading.Orbit.Insertion.Variation
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {B : Channel (width m) A}
    {hB : B.push q = q} {e : Estimates hB} {hh : Homogeneous q}
    {T : Series ι (regular hB) → (ι →₀ ℕ) → Module.End ℝ (regular hB)}
    {h : Series ι (regular hB)} {h₀ : Series.term 0 h = 0} {i : Site}

open Letter Letter.Center
open Meet.Restart.Layer (block gradient)

variable {V : ℝ → (ι →₀ ℕ) → Module.End ℝ (regular hB)}

theorem radial_scale_test (hT : ∀ s, Predicts (weight_box e (Center.scale s h)
    (Center.scale_zero s h₀)) cubes.box (T (Center.scale s h))) (d : ι →₀ ℕ) (f : regular hB) :
    Radial d.degree (fun s => T (Center.scale s h) d f) :=
  posterior_radial (h := fun s a => Series.term a (Center.scale s h))
    (fun s => Center.scale_zero s h₀) (scale_radial h₀) (fun s => (hT s).approaches) f d

theorem radial_missing_letter (hU : ∀ s, Predicts (weight_box e (Center.scale s h)
    (Center.scale_zero s h₀)) (puncture i) (V s))
    (x : ↥({i} : Finset Site) → A) (d : ι →₀ ℕ) :
    Radial d.degree (fun s => missingLetter e i x (V s) d) :=
  posterior_radial (h := fun s a => Series.term a (Center.scale s h))
    (fun s => Center.scale_zero s h₀) (scale_radial h₀) (fun s => (hU s).approaches)
      (likelihood e i x) d

omit [Fintype ι] in
theorem missing_base (hU : ∀ s, Predicts (weight_box e (Center.scale s h)
    (Center.scale_zero s h₀)) (puncture i) (V s))
    (x : ↥({i} : Finset Site) → A) (d : ι →₀ ℕ) :
    missingLetter e i x (V 0) d = numeratorRow e hh T h h₀ i x 0 d := by
  rw [numerator_origin]
  split
  · rename_i hd
    subst d
    exact (hU 0).letter_initial _
  rename_i hd
  have hu : Center.scale 0 h = 0 := by
    apply Series.ext
    intro d
    simp [Center.scale,term_linear]
  exact (hU 0).at_flat (at_zero_box _ _ hu) _ _ hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
