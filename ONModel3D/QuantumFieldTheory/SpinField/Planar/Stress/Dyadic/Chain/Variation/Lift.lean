module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Third

public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Differentiating a pullback along a second, fixed spatial direction

In the global coordinates of a sensor the inverse rigid velocity is
independent of the moving center. Symmetry of the second differential
allows one time derivative to pass through this spatial derivative.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation


open scoped ContDiff

abbrev Domain := ℝ × Point 2

def time (F : Domain → ℝ) (p : Domain) : ℝ :=
  fderiv ℝ F p ((1 : ℝ), 0)

def space (v : Point 2 → Point 2) (F : Domain → ℝ) (p : Domain) : ℝ :=
  fderiv ℝ F p ((0 : ℝ), v p.2)

variable {v : Point 2 → Point 2} {F G : Domain → ℝ}

theorem smooth_time (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (time F) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_space (h : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (space v F) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const.prodMk (hv.comp contDiff_snd))

theorem has_time (h : ContDiff ℝ ∞ F) (t : ℝ) (q : Point 2) :
    HasDerivAt (fun r => F (r, q)) (time F (t,q)) t :=
  (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q))

theorem space_line (h : ContDiff ℝ ∞ F) (v : Point 2 → Point 2) (t : ℝ) (q : Point 2) :
    HasDerivAt (fun r : ℝ => F (t, q + r • v q)) (space v F (t,q)) 0 := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).smul_const (v q)).const_add q
  rw [one_smul] at hd
  have he := (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const 0 t).prodMk hd)
  simp only [zero_smul, add_zero] at he
  exact he

theorem time_space (h : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ v) :
    time (space v F) = space v (time F) := by
  funext p
  obtain ⟨t, q⟩ := p
  have hg := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have ht := ((hg _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q))).clm_apply
      (hasDerivAt_const t ((0 : ℝ), v q))
  have hd := ((hasDerivAt_id' (0 : ℝ)).smul_const (v q)).const_add q
  rw [one_smul] at hd

  have hx := ((hg _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const 0 t).prodMk hd)).clm_apply (hasDerivAt_const 0 ((1 : ℝ), (0 : Point 2)))
  simp only [Function.comp_apply, zero_smul, add_zero, map_zero] at ht hx
  rw [(has_time (smooth_space h hv) t q).unique ht,
    (space_line (smooth_time h) v t q).unique hx]
  exact (h.contDiffAt.isSymmSndFDerivAt (x := (t,q)) (by simp)) _ _

theorem rigid_space (k : ℝ) (x : Point 2) (X : Motion) (q : Point 2) :
    speed k 0 X q = speed k x X (q - k • x) := by
  simp only [speed_eq, velocity, map_zero, LinearMap.zero_apply, add_zero, map_sub,
    LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_add]
  abel

variable {k : ℝ} {t : ℝ} {x : Point 2}

theorem space_reduce (h : ContDiff ℝ ∞ F) {f : Point 2 → ℝ}
    (he : ∀ q, F (t,q) = f (q - k • x)) (X : Motion) (q : Point 2)
    {d : ℝ} (hd : HasDerivAt (fun r => f (line k x X (q - k • x) r)) d 0) :
    space (speed k 0 X) F (t,q) = d := by
  have ha := space_line h (speed k 0 X) t q
  have hi : (fun r : ℝ => F (t, q + r • speed k 0 X q)) =
      fun r => f (line k x X (q - k • x) r) := by
    funext r
    rw [he, line, rigid_space k x X q]
    congr 1
    abel
  rw [hi] at ha
  exact ha.unique hd

open StatisticalMechanics.PhaseDiagram (SpinGroup)

theorem space_profile (h : ContDiff ℝ ∞ F) {W : Grid.Window} {g : SpinGroup 3}
    (he : ∀ q, F (t,q) = W.profile k none g (q - k • x)) (X : Motion) (q : Point 2) :
    space (speed k 0 X) F (t,q) = generator W k g x X (q - k • x) :=
  space_reduce h he X q (line_profile_derivative W k g x X _)

theorem space_generator (h : ContDiff ℝ ∞ F) {W : Grid.Window} {g : SpinGroup 3}
    {Y : Motion} (he : ∀ q, F (t,q) = generator W k g x Y (q - k • x))
    (X : Motion) (q : Point 2) :
    space (speed k 0 X) F (t,q) = orderedProfile W k g x X Y (q - k • x) :=
  space_reduce h he X q (generator_derivative W k g x X Y _)

theorem space_ordered (h : ContDiff ℝ ∞ F) {W : Grid.Window} {g : SpinGroup 3}
    {Y Z : Motion} (he : ∀ q, F (t,q) = orderedProfile W k g x Y Z (q - k • x))
    (X : Motion) (q : Point 2) :
    space (speed k 0 X) F (t,q) = thirdProfile W k g x X Y Z (q - k • x) := by
  apply space_reduce h he
  have hd := ((smooth_orderedProfile W k g x Y Z).differentiable
    (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (line_derivative k x X (q - k • x) 0)
  simp only [line_zero] at hd
  exact hd

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
