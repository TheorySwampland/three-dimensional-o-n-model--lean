module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Lens
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Partial
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Definition

/-! Differentiation of averages on a compact ball by a continuous formula for divided differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Function Filter MeasureTheory
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : (E → ℝ) → ℝ} {f g : E → ℝ}

variable (p : Lens L)
include p

theorem Lens.deriv {u v : ℝ → E → ℝ} (hu : Continuous (uncurry u))
    (hv : Continuous (uncurry v)) (hd : ∀ t y, HasDerivAt (fun s => u s y) (v t y) t)
    (t : ℝ) : HasDerivAt (fun s => L (u s)) (L (v t)) t := by
  let F (s : ℝ) (y : E) := ∫ r in (0:ℝ)..1, v (t + (s-t)*r) y
  have hc : Continuous (uncurry F) := by
    have c : Continuous (uncurry fun (q : ℝ × E) (r : ℝ) => v (t + (q.1-t)*r) q.2) :=
      hv.comp (f := fun z : (ℝ × E) × ℝ => (t + (z.1.1-t)*z.2,z.1.2)) (by fun_prop)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous c
      continuous_const
  have he : F t = v t := by ext; simp [F]
  have hdif (s : ℝ) : u s = fun y => u t y + (s-t)*F s y := by
    funext y
    have d (r : ℝ) : HasDerivAt (fun z => u (t + (s-t)*z) y)
        (v (t + (s-t)*r) y * (s-t)) r := by
      have h := (hd (t + (s-t)*r) y).comp r (((hasDerivAt_id' r).const_mul (s-t)).const_add t)
      simpa only [Function.comp_def, mul_one] using h
    have c : Continuous fun r => v (t + (s-t)*r) y :=
      hv.comp (f := fun r => (t + (s-t)*r,y)) (by fun_prop)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun r _ => d r) ((c.mul continuous_const).intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const,mul_one,mul_zero,add_zero,add_sub_cancel] at h
    unfold F
    linarith only [h]
  rw [hasDerivAt_iff_tendsto_slope,← he]
  refine (((p.continuous hc).tendsto _).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hst : s ≠ t := hs
  have cs : Continuous (F s) := hc.comp (continuous_const.prodMk continuous_id)
  have ct : Continuous (u t) := hu.comp (continuous_const.prodMk continuous_id)
  rw [slope_def_field]
  rw [hdif s, p.add (g := fun y => (s-t)*F s y) ct (continuous_const.mul cs), p.scale _ cs]
  field_simp
  ring

variable {I : Type} [Fintype I] [DecidableEq I] {u : (I → ℝ) → E → ℝ}
    {v : I → (I → ℝ) → E → ℝ}

omit [Fintype I] in
theorem Lens.partial (hu : Continuous (uncurry u)) (hv : ∀ i, Continuous (uncurry (v i)))
    (hd : ∀ i x y, HasDerivAt (fun s => u (update x i s) y) (v i x y) (x i))
    (i : I) (x : I → ℝ) :
    HasDerivAt (fun s => L (u (update x i s))) (L (v i x)) (x i) := by
  have c : Continuous fun q : ℝ × E => (update x i q.1,q.2) :=
    ((continuous_const (y := x)).update i continuous_fst).prodMk continuous_snd
  have h := p.deriv (u := fun s => u (update x i s)) (v := fun s => v i (update x i s))
    (hu.comp c) ((hv i).comp c) (fun t y => by simpa using hd i (update x i t) y) (x i)
  rwa [update_eq_self] at h

theorem Lens.smooth (hu : Continuous (uncurry u)) (hv : ∀ i, Continuous (uncurry (v i)))
    (hd : ∀ i x y, HasDerivAt (fun s => u (update x i s) y) (v i x y) (x i)) :
    ContDiff ℝ 1 (fun x => L (u x)) ∧
      ∀ i x, Elliptic.D i (fun z => L (u z)) x = L (v i x) := by
  have h := p.partial hu hv hd
  have hs : ContDiff ℝ 1 (fun x => L (u x)) :=
    Stiffness.Mark.contDiff_succ_of_partial (n := 0) h fun i =>
      contDiff_zero.mpr (p.continuous (hv i))
  exact ⟨hs,fun i x => (Stiffness.Mark.hasDerivAt_partial hs i x).unique (h i x)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
