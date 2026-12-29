module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.MissingWeight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.NormalizedGamma

/-! The integrated block potential gives the true normalized letter test on the stationary all-moment core. -/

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
open Meet.Restart.Layer (block)

theorem root_equation (he : Screen e) (hh : Homogeneous q)
    (hT : ∀ z (hz : Series.term 0 z = 0), Predicts
      (weight_box e z hz) cubes.box (T z))
    (h : Series ι (regular hB)) (hz : Series.term 0 h = 0) (i : Site) :
    ∃ U, Predicts (weight_box e h hz) (puncture i) U ∧
      RootEquation (weight_root e (rootCoordinate hh T h) (rootCoordinate_origin hh T hz) hh i) i U := by
  have hc := fun s => hT (Center.scale s h) (Center.scale_zero s hz)
  choose V hV using fun s => (hc s).deleted i
  have hv : Predicts (weight_box e h hz) (puncture i) (V 1) := by
    have hu : Center.scale 1 h = h := by
      apply Series.ext
      intro d
      simp [Center.scale,term_linear]
    have hm : ∀ {u : Series ι (regular hB)} (hu₀ : Series.term 0 u = 0), u = h →
        weight_box e u hu₀ = weight_box e h hz := by
      rintro _ _ rfl
      rfl
    have hw := hV 1
    rw [hm _ hu] at hw
    exact hw
  exact ⟨V 1,hv,path_numerator_root hz T hv (fun x => missing_normalized hh he hc hV x 1)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
