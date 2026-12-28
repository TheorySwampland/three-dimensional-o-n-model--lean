module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch

/-!
# Readings with a sign character

The two color reflections act on a reading by a character. The wall prediction
and the truncation keep the character. A bounded reading which is odd in each
color decays with twice the exponent of one distant source.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment

open Critical NonGaussian Filter MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report (wall)
open Stress.Fixed.Construction.Mesh.Grid (centered)
open scoped Topology

/-- The configuration τ is σ with the components chosen by e negated. -/
def Negated (e : Fin 2 → Bool) (σ τ : SpinConfiguration 2) : Prop :=
  ∀ (x : Site) (i : Fin 2), (τ x).val i = if e i then -(σ x).val i else (σ x).val i

/-- Negation of components multiplies the reading by χ. -/
def Colored (χ : (Fin 2 → Bool) → ℝ) (X : Observable) : Prop :=
  ∀ (e : Fin 2 → Bool) (σ τ : SpinConfiguration 2), Negated e σ τ → X τ = χ e * X σ

/-- The character of a reading which is odd in each color. -/
def cross (e : Fin 2 → Bool) : ℝ := (if e 0 then -1 else 1) * (if e 1 then -1 else 1)

variable {χ : (Fin 2 → Bool) → ℝ} {X Y : Observable} {r s : ℕ} {M : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem cross_unit (e : Fin 2 → Bool) : cross e = 1 ∨ cross e = -1 := by
  unfold cross
  cases e 0 <;> cases e 1 <;> simp

theorem colored_internal : Colored 1 X ↔ Fold.Internal X := by
  simp only [Colored, Fold.Internal, Negated, Pi.one_apply, one_mul]

theorem colored_crossed : Colored cross X ↔ Sign.Crossed X := Iff.rfl

theorem negated_rotate (e : Fin 2 → Bool) (σ : SpinConfiguration 2) :
    Negated e σ (rotateConfig (Fold.signs e) σ) := fun _ i => Fold.signs_apply e _ i

theorem Colored.sub (hX : Colored χ X) (hY : Colored χ Y) : Colored χ (X - Y) := fun e σ τ h => by
  rw [Pi.sub_apply, Pi.sub_apply, hX e σ τ h, hY e σ τ h, mul_sub]

theorem Colored.update (hX : Colored χ X) (hm : Measurable X) (s : ℕ) : Colored χ (wall s X) := by
  intro e σ τ h
  have he : τ = rotateConfig (Fold.signs e) σ := by
    funext x
    apply Subtype.ext
    ext i
    exact (h x i).trans (Fold.signs_apply e _ _).symm
  rw [he, Report.wall, gibbsAverage_finite hm, gibbsAverage_finite hm]
  change finiteExpectation betaChi (box (s-1)) (Fold.signs e ∘ (fun x => (σ x).val))
    (fun η => X (fillRegion _ (rotateConfig (Fold.signs e) σ) η)) = _
  rw [rotate_expectation]
  have hf (η : Pattern 2 (box (s-1))) :
      X (fillRegion _ (rotateConfig (Fold.signs e) σ) (rotatePattern (Fold.signs e) _ η)) =
        χ e * X (fillRegion _ σ η) := by
    rw [rotate_fill]
    exact hX e _ _ (negated_rotate e _)
  simp only [hf, finiteExpectation, mul_assoc, integral_const_mul, mul_div_assoc]

theorem Colored.odd (hX : Colored χ X) (hχ : ∀ e, χ e = 1 ∨ χ e = -1) {f : ℝ → ℝ}
    (hf : ∀ x, f (-x) = -f x) : Colored χ (fun σ => f (X σ)) := fun e σ τ h => by
  change f (X τ) = χ e * f (X σ)
  rw [hX e σ τ h]
  rcases hχ e with he | he <;> simp [he, hf]

theorem Colored.mean (hν : IsFreeBoundaryState betaChi ν) (hX : Colored cross X) :
    (∫ σ, X σ ∂ν.toMeasure) = 0 := by
  have hb := NonGaussian.Threshold.betaChi_pos.le
  have hi : IsIsotropic ν := by
    rw [(XY.unique_free hb).unique hν (XY.freeState_free hb)]
    exact XY.freeState_isotropic hb
  let U := Fold.signs ![true, false]
  have hp : MeasurePreserving (rotateConfig U) ν.toMeasure ν.toMeasure :=
    ⟨(rotateConfig _).measurable, congrArg ProbabilityMeasure.toMeasure (hi U)⟩
  have he := hp.integral_comp (rotateConfig U).measurableEmbedding X
  have hs (σ : SpinConfiguration 2) : X (rotateConfig U σ) = -X σ := by
    rw [hX _ _ _ (negated_rotate _ σ)]
    simp [cross]
  simp only [hs, integral_neg] at he
  exact neg_eq_self.mp he

theorem wall_norm {x : Site} (hs : 1 ≤ s) (hx : x ∈ cubeWall s) : (s : ℝ) ≤ ‖x‖ := by
  have h : ¬ ‖x‖ ≤ ((s-1 : ℕ) : ℝ) := fun h => (Finset.mem_sdiff.mp hx).2 (mem_box_norm.mpr h)
  have hz : ∃ i, (s : ℤ) ≤ |x i| := by
    by_contra hn
    push Not at hn
    refine h ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun i => ?_)
    rw [Int.norm_eq_abs]
    have := hn i
    exact_mod_cast (show |x i| ≤ ((s-1 : ℕ) : ℤ) by omega)
  obtain ⟨i, hi⟩ := hz
  refine le_trans ?_ (norm_le_pi_norm x i)
  rw [Int.norm_eq_abs]
  exact_mod_cast hi

/-- The sign of a real number, as an odd measurable function. -/
def side (x : ℝ) : ℝ := x / |x|

theorem side_neg (x : ℝ) : side (-x) = -side x := by rw [side, side, abs_neg, neg_div]

theorem side_bound (x : ℝ) : |side x| ≤ 1 := by
  rw [side, abs_div, abs_abs]
  exact div_self_le_one _

theorem side_mul (x : ℝ) : side x * x = |x| := by
  by_cases h : x = 0
  · simp [h]
  · rw [side, div_mul_eq_mul_div, div_eq_iff (abs_ne_zero.mpr h), abs_mul_abs_self]

/-- The sup bound for readings odd in each color. -/
theorem Colored.bounded {σ C K : ℝ} (hp : Thin.PowerOne σ C K) (hC : 0 ≤ C)
    (hX : Colored cross X) (hb : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site))
    (hM : ∀ ω, |X ω| ≤ M) (hr : 1 ≤ r) (hrs : r < s) (hk : K * r ≤ s) :
    prediction X s ≤ (2 * (C * ((r:ℝ)/s)^σ))^2 * M := by
  let Y := wall s X
  let G := fun ω => side (Y ω)
  have hY : IsBoundedObservable Y := hb.gibbsAverage _
  have hl : DependsOn Y (cubeWall s : Set Site) := wall_dependsOn (by omega) hb.1
    (hs.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hrs.le)))
  have hG : Measurable G := hY.1.div (continuous_abs.measurable.comp hY.1)
  have hG' (ω) : |G ω| ≤ 1 := side_bound _
  have hc : Sign.Crossed G := colored_crossed.mp ((hX.update hb.1 s).odd cross_unit side_neg)
  have hd : DependsOn G (cubeWall s : Set Site) := fun _ _ h => congrArg side (hl h)
  have he : prediction X s = ∫ ω, X ω * G ω ∂(freeCube s).toMeasure := by
    rw [prediction_wall hb.1]
    refine Eq.trans ?_ ((integral_wall_mul_gibbsAverage (by omega) ⟨hG, 1, hG'⟩ hd hb).trans
      (integral_congr_ae (.of_forall fun _ => mul_comm _ _)))
    exact integral_congr_ae (.of_forall fun ω => (side_mul (Y ω)).symm)
  rw [he]
  refine (le_abs_self _).trans ((Sign.crossed_pair (S := box r) (T := cubeWall s)
    (δ := C * ((r:ℝ)/s)^σ)
    (colored_crossed.mp hX) hc hb.1 hG hM hG' hs hd (Critical.Cut.box_subset (by omega))
    (Finset.sdiff_subset.trans (Critical.Cut.box_subset (by omega))) ?_ ⟨0, by simp [mem_box_norm]⟩
    ?_ (by positivity) ?_).trans_eq (by rw [mul_one]))
  · exact Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_sdiff.mp hy).2 (Critical.Cut.box_subset (by omega) hx)
  · exact Angle.wall_nonempty (by omega)
  · refine hp r s hr hk 0 _ _ _ (fun x hx => ?_) (fun x hx => ?_)
    · rw [sub_zero]
      exact mem_box_norm.mp hx
    · rw [sub_zero]
      exact wall_norm (by omega) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment
end
