module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.ZeroDensity

/-! The missing-site response at the undeformed potential has no higher orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Meet.Reading.Orbit.Insertion Reference.Action Reference.Action.Series MvPowerSeries

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {e : Estimates hk} {w : ℕ → Density ι e} {i : Site}
    {U : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

omit [Fintype ι] in
theorem Predicts.at_flat (k : Predicts w (puncture i) U) (hflat : ∀ n, (w n).operator = 1)
    (f : regular hk) (d : ι →₀ ℕ) (hd : d ≠ 0) : U d f = 0 := by
  apply Subtype.ext
  refine tendsto_nhds_unique (k.approaches d f) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  rw [flat_posterior e _ (hflat _),coeff_C,ite_eq_right hd]
  rfl

open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {m : ℕ} {B : Channel (width m) A} {hB : B.push q = q} {E : Estimates hB}

omit [Fintype ι] [DecidableEq ι] in
theorem at_zero_box (h : Series ι (regular hB)) (hz : Series.term 0 h = 0)
    (he : h = 0) (n : ℕ) : (weight_box E h hz n).operator = 1 := by
  subst h
  have hu : (fun d => Meet.Restart.Layer.potential hB n (Series.term d (0 : Series ι (regular hB)))) = 0 := by
    funext d
    rw [map_zero,Meet.Restart.Layer.potential_zero]
    rfl
  have ht : ∀ {J : (ι →₀ ℕ) → regular hB} (hJ : J 0 = 0), J = 0 →
      (boltzmann E J hJ).operator = 1 := by
    rintro _ _ rfl
    exact boltzmann_zero E
  exact ht _ hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
