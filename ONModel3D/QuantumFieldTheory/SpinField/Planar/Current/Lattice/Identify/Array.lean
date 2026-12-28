module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Bounds

/-!
# A clipped average of parallel bonds

The average of the bond current over a cube has a bounded second moment
at its wall, in units of the cube. After clipping, the remainder is
small in the reflection norm of a plane at a few times the cube size.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Screen.Flow
open Stress.Fixed.Sphere (Below mirrorSquare)
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal)
open QFTInfra.LatticeMaximalCorrelation renaming translate → slide
open Stress.Fixed.Construction.Displacement.Posterior (normMoment)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R T : ℕ} {C : ℝ} {X : Observable}

/-- The site at distance T below the plane. -/
def below (T : ℕ) : Site := Pi.single 0 (-(T : ℤ))

/-- Read an observable around the site at distance T below the plane. -/
def place (T : ℕ) (X : Observable) : Observable := fun σ => X (slide (below T) σ)

theorem apart_below (h : 8 * R < T) : Apart ![below T, -below T] R := by
  have hd : 16 * (R : ℝ) < dist (below T) (-below T) := by
    rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ (norm_le_pi_norm (below T - -below T) 0)
    rw [Int.norm_eq_abs]
    have he : (below T - -below T) 0 = -(2 * (T : ℤ)) := by
      simp [below]
      ring
    rw [he, Int.cast_neg, abs_neg, abs_of_nonneg (by positivity)]
    have hh : (8 * R : ℝ) < T := by exact_mod_cast h
    push_cast
    linarith
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hd
  · rw [dist_comm]
    exact hd
  · exact (hij rfl).elim

theorem reflect_shift (T : ℕ) (σ : SpinConfiguration 2) :
    (slide (-below T) σ) ∘ axisReflection 0 0 = slide (below T) (σ ∘ axisReflection 0 0) := by
  funext u
  simp only [Function.comp_apply, slide]
  congr 1
  funext i
  by_cases hi : i = 0
  · subst i
    simp [axisReflection, below]
    ring
  · simp [axisReflection, below, hi]

/-- One prediction factor for the cube and one for its mirror image. -/
theorem mirror_below (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hw : WallBound ν ![below T, -below T] R C) (h : 8 * R < T)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box R : Set Site)) :
    mirrorSquare ν 0 (place T X) ≤ C * prediction X R ^ 2 := by
  let m := Normal.axis 0
  let F : Fin 2 → Observable := ![X, fun σ => X (σ ∘ m.mirror 0)]
  have hF (i : Fin 2) : IsBoundedObservable (F i) := by
    fin_cases i
    · exact hX
    · exact hX.reindex _
  have hS (i : Fin 2) : DependsOn (F i) (box R : Set Site) := by
    fin_cases i
    · exact hs
    intro σ τ he
    refine hs fun u hu => he (m.mirror 0 u) ?_
    have h := (m.mirror_isometry 0).dist_eq u 0
    rw [show m.mirror 0 0 = 0 by simp, dist_zero_right, dist_zero_right] at h
    exact mem_box_norm.mpr (h.trans_le (mem_box_norm.mp hu))
  have hh := hw.estimate hν hR (apart_below h) hF hS
  have he (σ : SpinConfiguration 2) : boxWord ![below T, -below T] F σ =
      place T X σ * place T X (σ ∘ axisReflection 0 0) := by
    rw [boxWord, Fin.prod_univ_two]
    change X (slide (below T) σ) * X (slide (-below T) σ ∘ m.mirror 0) =
      X (slide (below T) σ) * X (slide (below T) (σ ∘ axisReflection 0 0))
    rw [← reflect_shift, ← Normal.axis_mirror]
  have hp : ∏ i, prediction (F i) R = prediction X R ^ 2 := by
    rw [Fin.prod_univ_two]
    change prediction X R * prediction (fun σ => X (σ ∘ m.mirror 0)) R = _
    rw [prediction_mirror, sq]
  simp only [he, hp] at hh
  exact (le_abs_self _).trans hh

/-- The sum of all parallel bonds of a cube, divided by its size. -/
def bondSum (r : ℕ) (i : Fin 3) : Observable := (r : ℝ)⁻¹ • array r i fun _ => 1

theorem bondSum_continuous (r : ℕ) (i : Fin 3) : Continuous (bondSum r i) :=
  continuous_const.smul (array_continuous r i _)

theorem bondSum_local {r : ℕ} (hr : 0 < r) (i : Fin 3) :
    DependsOn (bondSum r i) (box (3 * r) : Set Site) :=
  fun _ _ h => congrArg ((r : ℝ)⁻¹ * ·) ((array_local hr i _).depends h)

theorem scale_average (ρ : Measure (SpinConfiguration 2)) (U : Finset Site) (c : ℝ) (X : Observable) :
    (∫ σ, gibbsAverage U (c • X) σ ^ 2 ∂ρ) = c ^ 2 * ∫ σ, gibbsAverage U X σ ^ 2 ∂ρ := by
  simp only [gibbsAverage, Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_pow]

private theorem bondSum_scale {V : ℝ} {r : ℕ} (hr : 0 < r) (i : Fin 3) (h : SquareAt V r) :
    (∫ σ, gibbsAverage (box (3 * r - 1)) (bondSum r i) σ ^ 2 ∂(freeCube (3 * r)).toMeasure) ≤ V := by
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hs := h i (fun _ => 1) fun _ => (abs_one (α := ℝ)).le
  have hs' : (∫ σ, gibbsAverage (box (3 * r - 1)) (array r i fun _ => 1) σ ^ 2
      ∂(freeCube (3 * r)).toMeasure) ≤ V * (r : ℝ) ^ 2 := by
    simpa only [normMoment, Displacement.Report.wall, sq_abs] using hs
  rw [bondSum, scale_average, inv_pow, inv_mul_le_iff₀ (pow_pos hp 2)]
  exact hs'.trans_eq (mul_comm _ _)

theorem bondSum_square (ht : Current.BoundedTwist) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ V : ℝ, 0 < V ∧ ∀ r : ℕ, 0 < r → ∀ i : Fin 3,
      (∫ σ, gibbsAverage (box (3 * r - 1)) (bondSum r i) σ ^ 2 ∂(freeCube (3 * r)).toMeasure) ≤ V := by
  have hb : BoundedPrediction :=
    (Stress.Fixed.Gap.Screen.Period.boundedMirror hν ht).predictions hν ht
  obtain ⟨V, hV, h⟩ := bounded_square ht hb
  exact ⟨V, hV, fun r hr i => bondSum_scale hr i (h r hr)⟩

/-- Clipping at a high level leaves a small reflected remainder. The
second moment of the clipped average does not depend on the level. -/
theorem clip_average (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ D : ℝ, 0 < D → ∀ᶠ r : ℕ in atTop, ∀ i : Fin 3,
      ∃ Y : Observable, IsBoundedObservable Y ∧ DependsOn Y (box (3 * r) : Set Site) ∧
        (∀ σ, |Y σ| ≤ D) ∧ (∫ σ, Y σ ^ 2 ∂ν.toMeasure) ≤ A ^ 2 ∧
        ∀ T : ℕ, 24 * r < T → mirrorSquare ν 0 (place T (bondSum r i - Y)) ≤ (B / D) ^ 2 := by
  obtain ⟨V, hV, hv⟩ := bondSum_square ht hν
  obtain ⟨C₁, hC₁, hc₁⟩ := cost_inner ht
  obtain ⟨C₂, hC₂, hc₂⟩ := wall_of_twist hν ht 2
  refine ⟨Real.sqrt (C₁ * V), Real.sqrt C₂ * V, by positivity, by positivity, fun D hD => ?_⟩
  have hg : Tendsto (fun r : ℕ => 3 * r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left r (by decide : 0 < 3)) tendsto_id
  filter_upwards [hg.eventually hc₂, eventually_gt_atTop 0] with r hw hr i
  have hR : 0 < 3 * r := by omega
  have hx := bondSum_continuous r i
  have hX := IsBoundedObservable.of_continuous hx
  have hs := bondSum_local hr i
  let Z := gibbsAverage (box (3 * r - 1)) (bondSum r i)
  let Y : Observable := fun σ => Trim.clip D (Z σ)
  have hZ : Continuous Z := update_continuous hx _
  have hl := wall_dependsOn hR hX.1 hs
  have hY : IsBoundedObservable Y := Trim.bounded_clip hD.le hZ.measurable
  have hy : DependsOn Y (box (3 * r) : Set Site) := fun _ _ he => congrArg (Trim.clip D)
    (hl fun x h => he x (Finset.sdiff_subset h))
  have hYc : Continuous Y := continuous_const.min (continuous_const.max hZ)
  refine ⟨Y, hY, hy, fun _ => Trim.clip_bound hD.le _, ?_, fun T hT => ?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    have h₁ := wall_square hν hC₁ hR (hc₁ (3 * r) (by omega)) (hX.gibbsAverage _) hl
    have h₂ : normMoment (3 * r) 2 Z ≤ V := by
      refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))) (hv r hr i)
      exact sq_abs _
    refine le_trans (integral_mono ((hYc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hZ.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) fun σ => ?_)
      (h₁.trans (mul_le_mul_of_nonneg_left h₂ hC₁.le))
    change Trim.clip D (Z σ) ^ 2 ≤ Z σ ^ 2
    simpa only [sq_abs] using clip_sq hD (Z σ)
  · have hp : prediction (bondSum r i - Y) (3 * r) ≤ V / D :=
      (clip_prediction hR hx hs hD).trans (div_le_div_of_nonneg_right (hv r hr i) hD.le)
    have h₁ := mirror_below hν hR (hw _ (apart_below (by omega : 8 * (3 * r) < T)))
      (by omega) (hX.sub hY) (fun _ _ he => congrArg₂ (· - ·) (hs he) (hy he))
    refine h₁.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (prediction_nonneg _ _) hp 2) hC₂.le).trans_eq ?_)
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hC₂.le]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
