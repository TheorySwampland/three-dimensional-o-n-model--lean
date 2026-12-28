module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Moment

/-!
# A transverse gradient estimate at any lattice scale

First estimate moments of arbitrarily large order for one fixed local
reading. The eventual constants can depend on that reading. The midpoint
inequality removes those constants and gives the first-order bound at
every height, without any lower bound on its reflected square.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState translate
  shift incr shift_zero shift_shift shift_sub shift_incr)
open Filter

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i k : Fin 3}
  {h : ℤ} {X : Observable} {u d p : ℕ}

theorem axis_step (k : Fin 3) (u : ℕ) :
    (u : ℤ) • (Normal.axis k).v = Pi.single k (u : ℤ) := by
  funext j
  by_cases hj : j = k <;> simp [hj]

theorem tangential (hik : i ≠ k) (u : ℕ) :
    (Pi.single k (u : ℤ) : Site) i = 0 := by simp [hik]

private theorem large_moments (hr : IsReflectionPositiveState ν.toMeasure) (hik : i ≠ k)
    (hX : Local (upper i h) X) (hu : 0 < u) (hud : u ≤ d) (hp : ratioCost * d ≤ p) :
    ∃ B : ℝ, ∀ᶠ m in atTop, moment ν i h p (Pi.single k (u : ℤ)) X m ≤
      B * (((u : ℝ) / (16 * d))^2)^m := by
  obtain ⟨C,hC⟩ := hX.1.2
  obtain ⟨A,hA,hsub,hL⟩ := hX.restrict ν
  refine ⟨expense (C^2),?_⟩
  have hd := hu.trans_le hud
  filter_upwards [eventually_gt_atTop 0,transverse_bound hA k hd] with m hm hwidth
  let l := h - (m : ℤ) * p
  let Y := flip i l X
  let n := Normal.axis i
  have hY : IsLocalL2 ν.toMeasure (n.mirror (2*l) '' A) Y :=
    hL.pullback (n.mirror_preserving hr _)
  have hsec := sections hr hik hA (hA.image _) hL hY hC (fun σ => hC _)
    (width_pos hm hd) (fit_reflected hik hsub hp hwidth)
  rw [← pow_mul]
  refine (le_abs_self _).trans ?_
  unfold moment
  rw [pair_difference hr hX.1 _ (tangential hik u)]
  refine square_difference hm hu hud (sq_nonneg C) hsec ?_
  intro j
  rw [sample,offset_path,mul_smul,axis_step]
  rfl

/-- A tangential difference of stride u costs u/(16 d) in reflected
seminorm after a retreat of at least ratioCost times d. -/
theorem gradient (hr : IsReflectionPositiveState ν.toMeasure) (hik : i ≠ k)
    (hX : Local (upper i h) X) {u d p : ℕ} (hu : 0 < u) (hud : u ≤ d)
    (hp : ratioCost * d ≤ p) :
    pair ν i (h - p) (incr (Pi.single k (u : ℤ)) X) (incr (Pi.single k (u : ℤ)) X) ≤
      ((u : ℝ) / (16 * d))^2 * pair ν i h X X := by
  obtain ⟨B,hB⟩ := large_moments hr hik hX hu hud hp
  have hd := hu.trans_le hud
  have h := initial_ratio (by positivity)
    (moment_nonneg hr hX (tangential hik u))
    (moment_midpoint hr hX (tangential hik u)) hB
  simpa only [moment,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,sub_zero,
    Function.iterate_one,Function.iterate_zero_apply] using h

theorem Local.flip_lower (hX : Local (lower i h) X) (b : ℤ) :
    Local (upper i (2*b-h)) (Slide.flip i b X) := by
  apply hX.pull ((Normal.axis i).mirror (2*b))
  intro x hx
  change x i ≤ h at hx
  change _ ≤ (Normal.axis i).mirror (2*b) x i
  rw [Normal.axis_mirror,QFTInfra.LatticeMaximalCorrelation.axisReflection,Function.update_self]
  omega

/-- The same estimate for a reading below the mirror. -/
theorem gradient_lower (hr : IsReflectionPositiveState ν.toMeasure) (hik : i ≠ k)
    (hX : Local (lower i h) X) {u d p : ℕ} (hu : 0 < u) (hud : u ≤ d)
    (hp : ratioCost * d ≤ p) :
    pair ν i (h + p) (incr (Pi.single k (u : ℤ)) X) (incr (Pi.single k (u : ℤ)) X) ≤
      ((u : ℝ) / (16 * d))^2 * pair ν i h X X := by
  have hF := hX.flip_lower h
  rw [show 2*h-h = h by ring] at hF
  let a : Site := Pi.single k (u : ℤ)
  have he : incr a (flip i h X) = flip i h (incr a X) := by
    have ha : a i = 0 := tangential hik u
    change _ = (Normal.axis i).reflect (2*h) (shift a X) - flip i h X
    rw [Normal.reflect_shift,Normal.axis_ht,ha,mul_zero,sub_zero]
    rfl
  have hg := gradient hr hik hF hu hud hp
  rw [he,pair_flip hr (bounded_delta hX.1 a),pair_flip hr hX.1,
    show 2*h-(h-p) = h+p by ring,show 2*h-h = h by ring] at hg
  exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
