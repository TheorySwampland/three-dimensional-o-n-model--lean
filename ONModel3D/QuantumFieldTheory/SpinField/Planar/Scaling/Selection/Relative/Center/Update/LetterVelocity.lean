module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.NormalizedPath
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Cross

/-! Posterior response along the straight ray has precisely the projected letter score. -/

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

open Meet.Restart.Layer (block)
open Letter Letter.Center

variable {V : ℝ → (ι →₀ ℕ) → Module.End ℝ (regular hB)}

omit [Fintype ι] in
theorem scale_speed (h : Series ι (regular hB)) (a : ι →₀ ℕ) (t : ℝ) :
    velocity (fun s => Series.term a (Center.scale s h)) t = Series.term a h := by
  apply HasVelocity.eq
  intro L
  simpa only [Center.scale,term_linear,LinearMap.smul_apply,LinearMap.id_apply,
    map_smul,smul_eq_mul,one_mul] using (hasDerivAt_id' t).mul_const (L (Series.term a h))

theorem letter_speed (hh : Homogeneous q) (he : Screen e)
    (hT : ∀ s, Predicts (weight_box e (Center.scale s h) (Center.scale_zero s h₀))
      cubes.box (T (Center.scale s h)))
    (hU : ∀ s, Predicts (weight_box e (Center.scale s h) (Center.scale_zero s h₀))
      (puncture i) (V s))
    (x y : ↥({i} : Finset Site) → A) (t : ℝ) :
    convolve (missingLetter e i y (V t))
        (fun d => velocity (fun s => missingLetter e i x (V s) d) t) -
      convolve (missingLetter e i x (V t))
        (fun d => velocity (fun s => missingLetter e i y (V s) d) t) =
      convolve (convolve (missingLetter e i x (V t)) (missingLetter e i y (V t)))
        (pathScore e hh T h i x t - pathScore e hh T h i y t) := by
  have h₁ := cross_velocity hh he (h := fun s => Center.scale s h)
    (fun s => Center.scale_zero s h₀) (scale_radial h₀) hT hU x y t
  simp_rw [scale_speed] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
