module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary

/-! When the detector is linear along the ray, only the stationary
inverse can produce its full input coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis


open Filter Finset Module Reference Reference.Action Reference.Action.Series MvPowerSeries
open scoped Classical Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {a : ι → MvPowerSeries κ ℝ}


open Letter (Pattern column column_map)
open Letter.Period (StationaryCoordinates)

variable {A V : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : Letter.Pattern A → MvPowerSeries ι ℝ} {c : ℕ} {K : Channel c A}
    {q : Letters A} {b : Basis ι ℝ V} {F : ι → MvPowerSeries ι ℝ}
    (w : StationaryCoordinates K b p q F)
    {u : ι → MvPowerSeries Unit ℝ} {y : ι → ℝ}

theorem column_origin (i : ι) :
    constantCoeff (column b w.detector _ p i - C (w.offset i)) = 0 := by
  rw [← subst_base w.centered,w.left,constantCoeff_X]

theorem detector (hu : ∀ i, constantCoeff (u i) = 0)
    (h : ∀ n : ℕ, ∀ i, coeff (Finsupp.single () (n+1))
      (column b w.detector _ (subst u ∘ p) i) = if n = 0 then y i else 0) :
    u = subst (line y) ∘ w.inverse := by
  let φ := fun i => column b w.detector _ p i - C (w.offset i)
  have hφ : ∀ i, constantCoeff (φ i) = 0 := column_origin w
  have hm := hasSubst_of_constantCoeff_zero hu
  have he : subst u ∘ φ = line y := by
    funext i
    apply ray_ext
    · rw [Function.comp_apply,subst_base hu,hφ,line_zero]
    intro n
    have hn : Finsupp.single () (n+1) ≠ (0 : Unit →₀ ℕ) := by simp
    have hc : subst u (column b w.detector _ p i) = column b w.detector _ (subst u ∘ p) i :=
      by simpa only [coe_substAlgHom,Function.comp_apply] using congrFun (column_map b w.detector (substAlgHom hm) p) i
    unfold φ
    rw [Function.comp_apply,subst_sub hm,hc,subst_C,map_sub,coeff_C_of_ne_zero hn,
      sub_zero,h,line_coeff]
  funext i
  rw [Function.comp_apply,← he]
  change u i = subst (fun j => subst u (φ j)) (w.inverse i)
  rw [← subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero hφ) hm,show subst φ (w.inverse i) = X i from w.right i,
    subst_X hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
