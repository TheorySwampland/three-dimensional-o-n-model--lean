module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Moment
import Mathlib.Tactic.Ring

/-! Rotating one difference angle removes the tangential derivative.
The derivative of the radial insertion is then an insertion of the
Cartesian derivative, with the radius as its only prefactor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram XY
open scoped Topology

variable {I : Type} [Fintype I] [DecidableEq I]

open StatisticalMechanics.Stiffness.Spectator (hasDerivAt_re hasDerivAt_im)

private abbrev Observable (I : Type) := (I → Circle) → (I → ℝ) → (I → ℝ) → ℝ

private def sampleValue (F : Observable I) (r : I → ℝ) (z : Sample I) : ℝ :=
  F z.1 (first r z) (second r z)

private def turn (a : I) (t : ℝ) (z : Sample I) : Sample I :=
  ((1, Pi.mulSingle a (Circle.exp t)) : Sample I) * z

omit [Fintype I] [DecidableEq I] in
private theorem sampleValue_cont {F : Observable I}
    (hF : Continuous (fun z : (I → Circle) × (I → ℝ) × (I → ℝ) => F z.1 z.2.1 z.2.2)) :
    Continuous (Function.uncurry (sampleValue F)) := by
  have hx : Continuous (fun z : (I → ℝ) × Sample I => first z.1 z.2) :=
    continuous_pi fun i => ((continuous_apply i).comp continuous_fst).mul
      (continuous_re.comp ((continuous_apply i).comp continuous_snd.snd))
  have hy : Continuous (fun z : (I → ℝ) × Sample I => second z.1 z.2) :=
    continuous_pi fun i => ((continuous_apply i).comp continuous_fst).mul
      (continuous_im.comp ((continuous_apply i).comp continuous_snd.snd))
  exact hF.comp (continuous_snd.fst.prodMk (hx.prodMk hy))

omit [Fintype I] in
private theorem continuous_turn (a : I) : Continuous (Function.uncurry (turn a)) := by
  have h : Continuous (fun z : ℝ × Sample I => (Pi.mulSingle a (Circle.exp z.1) : I → Circle)) := by
    apply continuous_pi
    intro i
    by_cases hi : i = a
    · subst i
      simp only [Pi.mulSingle_eq_same]
      exact Circle.exp.continuous.comp continuous_fst
    · simp only [Pi.mulSingle_eq_of_ne hi]
      exact continuous_const
  exact (continuous_const.prodMk h).mul continuous_snd

omit [Fintype I] in
private theorem turn_zero (a : I) (z : Sample I) : turn a 0 z = z := by
  simp [turn]

private theorem integral_turn (a : I) (t : ℝ) (f : Sample I → ℝ) :
    (∫ z, f (turn a t z) ∂law I) = ∫ z, f z ∂law I :=
  integral_mul_left_eq_self (μ := (product I).prod (product I))
    f (1, Pi.mulSingle a (Circle.exp t))

private def Partial (a : I) (F X Y : Observable I) : Prop :=
  ∀ (u : I → Circle) (x y : I → ℝ) (α β : ℝ → ℝ) (v w : ℝ),
    α 0 = 0 → β 0 = 0 → HasDerivAt α v 0 → HasDerivAt β w 0 →
    HasDerivAt (fun t : ℝ => F u (x + α t • Pi.single a (1:ℝ)) (y + β t • Pi.single a (1:ℝ)))
      (v * X u x y + w * Y u x y) 0

omit [Fintype I] in
private theorem Partial.move {a : I} {F X Y : Observable I} (hd : Partial a F X Y)
    (u : I → Circle) (x y : ℝ → I → ℝ) (v w t : ℝ)
    (hx : HasDerivAt (fun s => x s a) v t) (hy : HasDerivAt (fun s => y s a) w t)
    (hxe : ∀ s i, i ≠ a → x s i = x t i) (hye : ∀ s i, i ≠ a → y s i = y t i) :
    HasDerivAt (fun s => F u (x s) (y s)) (v * X u (x t) (y t) + w * Y u (x t) (y t)) t := by
  let d (f : ℝ → I → ℝ) (s : ℝ) := f (s+t) a - f t a
  have d0 (f) : d f 0 = 0 := by simp [d]
  have deriv {f : ℝ → I → ℝ} {b : ℝ} (h : HasDerivAt (fun s => f s a) b t) :
      HasDerivAt (d f) b 0 := by
    have h' : HasDerivAt (fun s => f s a) b (0+t) := by simpa using h
    exact (h'.comp_add_const 0 t).sub_const _
  have h := hd u (x t) (y t) (d x) (d y) v w (d0 x) (d0 y) (deriv hx) (deriv hy)
  have hm (s : ℝ) (f : ℝ → I → ℝ) (hf : ∀ s i, i ≠ a → f s i = f t i) :
      f s = f t + d f (s - t) • Pi.single a (1 : ℝ) := by
    funext i
    by_cases hi : i = a
    · subst i
      simp [d]
    · simp [Pi.single_eq_of_ne hi, hf s i hi]
  rw [← sub_self t] at h
  refine (h.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact congrArg₂ (F u) (hm s x hxe) (hm s y hye)

private def radial (a : I) (F X Y : Observable I) (r : I → ℝ) (z : Sample I) : ℝ :=
  re (z.2 a) * sampleValue F r z + first r z a *
    (re (z.2 a) * sampleValue X r z + im (z.2 a) * sampleValue Y r z)

private def angular (a : I) (F X Y : Observable I) (r : I → ℝ) (z : Sample I) : ℝ :=
  re (z.2 a) * sampleValue F r z + im (z.2 a) *
    (r a * -im (z.2 a) * sampleValue X r z + r a * re (z.2 a) * sampleValue Y r z)

omit [Fintype I] in
private theorem radial_deriv {a : I} {F X Y : Observable I} (hd : Partial a F X Y)
    (r : I → ℝ) (t : ℝ) (z : Sample I) :
    HasDerivAt (fun s : ℝ => first (r + s • Pi.single a 1) z a *
      sampleValue F (r + s • Pi.single a 1) z)
      (radial a F X Y (r + t • Pi.single a 1) z) t := by
  have hx : HasDerivAt (fun s : ℝ => first (r + s • Pi.single a 1) z a) (re (z.2 a)) t := by
    simpa only [first, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, one_mul]
      using ((hasDerivAt_id' t).const_add (r a)).mul_const (re (z.2 a))
  have hy : HasDerivAt (fun s : ℝ => second (r + s • Pi.single a 1) z a) (im (z.2 a)) t := by
    simpa only [second, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, one_mul]
      using ((hasDerivAt_id' t).const_add (r a)).mul_const (im (z.2 a))
  exact hx.fun_mul (hd.move z.1 (fun s => first (r + s • Pi.single a 1) z)
    (fun s => second (r + s • Pi.single a 1) z) _ _ _ hx hy
    (fun s i hi => by simp [first, Pi.single_eq_of_ne hi])
    (fun s i hi => by simp [second, Pi.single_eq_of_ne hi]))

omit [Fintype I] in
private theorem angular_deriv {a : I} {F X Y : Observable I} (hd : Partial a F X Y)
    (r : I → ℝ) (t : ℝ) (z : Sample I) :
    HasDerivAt (fun s : ℝ => im ((turn a s z).2 a) * sampleValue F r (turn a s z))
      (angular a F X Y r (turn a t z)) t := by
  have h (s) : (turn a s z).2 a = Circle.exp s * z.2 a := by simp [turn]
  have hx : HasDerivAt (fun s : ℝ => first r (turn a s z) a)
      (r a * -im ((turn a t z).2 a)) t := by
    simp only [first, h]
    exact (hasDerivAt_re (z.2 a) t).const_mul _
  have hi : HasDerivAt (fun s : ℝ => im ((turn a s z).2 a)) (re ((turn a t z).2 a)) t := by
    simp only [h]
    exact hasDerivAt_im (z.2 a) t
  have hF := hd.move z.1 (fun s => first r (turn a s z)) (fun s => second r (turn a s z))
    _ _ _ hx (hi.const_mul (r a))
    (fun s i hi => by simp [first, turn, Pi.mulSingle_eq_of_ne hi])
    (fun s i hi => by simp [second, turn, Pi.mulSingle_eq_of_ne hi])
  have he (s) : (turn a s z).1 = z.1 := one_mul _
  simp only [angular, sampleValue, he]
  exact hi.fun_mul hF

omit [Fintype I] [DecidableEq I] in
private theorem diff (a : I) (F X Y : Observable I) (r : I → ℝ) (z : Sample I) :
    radial a F X Y r z - angular a F X Y r z = r a * sampleValue X r z := by
  have h : re (z.2 a) * re (z.2 a) + im (z.2 a) * im (z.2 a) = 1 := by
    rw [re, im, ← Complex.normSq_apply, ← Complex.sq_norm, Circle.norm_coe, one_pow]
  rw [radial, angular, first]
  calc
    _ = r a * sampleValue X r z * (re (z.2 a) * re (z.2 a) + im (z.2 a) * im (z.2 a)) := by ring
    _ = _ := by rw [h, mul_one]

/-- A cosine insertion is the radial primitive of the Cartesian derivative.
Other coordinates and the center angles remain fixed during differentiation. -/
theorem disk_deriv (r : I → ℝ) (a : I) (F X Y : (I → Circle) → (I → ℝ) → (I → ℝ) → ℝ)
    (hF : Continuous (fun z : (I → Circle) × (I → ℝ) × (I → ℝ) => F z.1 z.2.1 z.2.2))
    (hX : Continuous (fun z : (I → Circle) × (I → ℝ) × (I → ℝ) => X z.1 z.2.1 z.2.2))
    (hY : Continuous (fun z : (I → Circle) × (I → ℝ) × (I → ℝ) => Y z.1 z.2.1 z.2.2))
    (hd : ∀ (u : I → Circle) (x y : I → ℝ) (α β : ℝ → ℝ) (v w : ℝ),
      α 0 = 0 → β 0 = 0 → HasDerivAt α v 0 → HasDerivAt β w 0 →
      HasDerivAt (fun t : ℝ => F u (x + α t • Pi.single a (1:ℝ)) (y + β t • Pi.single a (1:ℝ)))
        (v * X u x y + w * Y u x y) 0) :
    HasDerivAt (fun t : ℝ => ∫ z, first (r + t • Pi.single a 1) z a *
      F z.1 (first (r + t • Pi.single a 1) z) (second (r + t • Pi.single a 1) z) ∂law I)
      (r a * ∫ z, X z.1 (first r z) (second r z) ∂law I) 0 := by
  have hR : Continuous (fun z : Sample I => re (z.2 a)) :=
    continuous_re.comp ((continuous_apply a).comp continuous_snd)
  have hI : Continuous (fun z : Sample I => im (z.2 a)) :=
    continuous_im.comp ((continuous_apply a).comp continuous_snd)
  have hA : Continuous (Function.uncurry (radial a F X Y)) := by
    have hs : Continuous (fun p : (I → ℝ) × Sample I => first p.1 p.2 a) :=
      ((continuous_apply a).comp continuous_fst).mul (hR.comp continuous_snd)
    exact ((hR.comp continuous_snd).mul (sampleValue_cont hF)).add
      (hs.mul (((hR.comp continuous_snd).mul (sampleValue_cont hX)).add
        ((hI.comp continuous_snd).mul (sampleValue_cont hY))))
  have hr : Continuous (fun t : ℝ => r + t • (Pi.single a (1 : ℝ) : I → ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have dr := Infrared.hasDerivAt_integral_compact (μ := law I)
    (fun t z => first (r + t • Pi.single a 1) z a * sampleValue F (r + t • Pi.single a 1) z)
    (fun t z => radial a F X Y (r + t • Pi.single a 1) z)
    (fun _ => by
      refine Continuous.mul ?_ ((sampleValue_cont hF).comp (continuous_const.prodMk continuous_id))
      exact continuous_const.mul hR)
    (by exact hA.comp ((hr.comp continuous_fst).prodMk continuous_snd)) (radial_deriv hd r) 0
  have hfc : Continuous (sampleValue F r) :=
    (sampleValue_cont hF).comp (continuous_const.prodMk continuous_id)
  have hxc : Continuous (sampleValue X r) :=
    (sampleValue_cont hX).comp (continuous_const.prodMk continuous_id)
  have hyc : Continuous (sampleValue Y r) :=
    (sampleValue_cont hY).comp (continuous_const.prodMk continuous_id)
  have hb : Continuous (angular a F X Y r) :=
    (hR.mul hfc).add (hI.mul (((continuous_const.mul hI.neg).mul hxc).add
      ((continuous_const.mul hR).mul hyc)))
  have dt := Infrared.hasDerivAt_integral_compact (μ := law I)
    (fun t z => im ((turn a t z).2 a) * sampleValue F r (turn a t z))
    (fun t z => angular a F X Y r (turn a t z))
    (fun _ => (hI.mul hfc).comp ((continuous_turn a).comp (continuous_const.prodMk continuous_id)))
    (hb.comp (continuous_turn a)) (angular_deriv hd r) 0
  have hz : (∫ z, angular a F X Y r z ∂law I) = 0 := by
    simp only [turn_zero] at dt
    exact dt.unique ((hasDerivAt_const (0 : ℝ)
      (∫ z, im (z.2 a) * sampleValue F r z ∂law I)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => integral_turn a t (fun z => im (z.2 a) * sampleValue F r z)))
  have ha : Continuous (radial a F X Y r) := hA.comp (continuous_const.prodMk continuous_id)
  refine dr.congr_deriv ?_
  simp only [zero_smul, add_zero]
  rw [← sub_zero (∫ z, radial a F X Y r z ∂law I), ← hz, ← integral_sub
    (ha.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hb.integrable_of_hasCompactSupport (.of_compactSpace _)), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (diff a F X Y r))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold
end
