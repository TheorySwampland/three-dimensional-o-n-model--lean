module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Motion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Real
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Result

/-! Shapes of fixed kinds, weights and distances near a site are a reflection family, and the
near bound of their reflected squares is their size, so the distant two-block estimate
applies with constants which do not depend on the scale, item 7 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory ProbabilityTheory
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction (Family Cap)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_nonneg complex_split
  complex_continuous)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 shift translate)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R n : ℕ} {κ : Fin n → Bool} {w : Fin n → ℝ} {τ c : ℝ} {r : ℕ} {a : Fin n → Atom} {x : Site}
  {b : Bool}

/-- A shape in the ball of radius `r` around the site `x`. -/
def Patch (κ : Fin n → Bool) (w : Fin n → ℝ) (τ : ℝ) (R r : ℕ) (x : Site) (a : Fin n → Atom) : Prop :=
  Shape κ w τ R a ∧ ∀ k, ∀ y ∈ (a k).region, dist y x ≤ r

/-- The real or the imaginary part. -/
def part (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

theorem continuous_part (b : Bool) : Continuous (part b) := by
  cases b
  · exact Complex.continuous_im
  · exact Complex.continuous_re

theorem abs_part_le (b : Bool) (z : ℂ) : |part b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_im_le_norm z
  · exact Complex.abs_re_le_norm z

/-- The parts of the values of the cells at a site, with a common factor. -/
def signals (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (κ : Fin n → Bool)
    (w : Fin n → ℝ) (τ : ℝ) (R r : ℕ) (c : ℝ) (x : Site) (F : SpinConfiguration N → ℝ) : Prop :=
  ∃ (a : Fin n → Atom) (b : Bool), Patch κ w τ R r x a ∧
    F = fun σ => c * part b (value i j ν R (List.ofFn a) σ)

theorem Patch.push (h : Patch κ w τ R r x a) {θ : Site → Site} (hθ : Isometry θ) :
    Patch κ w τ R r (θ x) fun k => (a k).push θ := by
  refine ⟨h.1.push hθ,fun k y hy => ?_⟩
  obtain ⟨z,hz,rfl⟩ := region_push hy
  rw [hθ.dist_eq]
  exact h.2 k z hz

theorem Patch.congr (h : Patch κ w τ R r x a) {σ σ' : SpinConfiguration N}
    (he : ∀ y ∈ Metric.closedBall x (r:ℝ), σ y = σ' y) :
    value i j ν R (List.ofFn a) σ = value i j ν R (List.ofFn a) σ' :=
  value_congr fun d hd y hy => by
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hd
    exact he y (Metric.mem_closedBall.mpr (h.2 k y hy))

theorem continuous_signal (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (W : List Atom) (b : Bool) (c : ℝ) :
    Continuous fun σ : SpinConfiguration N => c * part b (value i j ν R W σ) :=
  continuous_const.mul ((continuous_part b).comp (continuous_value i j ν R W))

theorem square_part (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (W : List Atom) (b : Bool) (c : ℝ) :
    MemLp (fun σ => c * part b (value i j ν R W σ)) 2 ν.toMeasure :=
  (continuous_signal i j ν R W b c).memLp_of_hasCompactSupport (.of_compactSpace _)

theorem family (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hc : 0 ≤ c)
    (hB : c * ∏ k, (w k / unit i j ν R (κ k)) ≤ 1) :
    Family ν.toMeasure r (signals i j ν κ w τ R r c) := by
  refine ⟨(Growth.reflected h).1,?_,?_,?_,?_⟩
  · rintro x _ ⟨a,b,ha,rfl⟩
    exact ⟨(continuous_signal i j ν R _ b c).measurable,square_part i j ν R _ b c,
      fun σ σ' he => by
        rw [ha.congr fun y hy => he y hy]⟩
  · rintro x _ ⟨a,b,ha,rfl⟩
    refine (variance_le_expectation_sq
      (continuous_signal i j ν R _ b c).aestronglyMeasurable).trans ?_
    have h1 (σ : SpinConfiguration N) : (c * part b (value i j ν R (List.ofFn a) σ)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one,abs_mul,abs_of_nonneg hc]
      refine le_trans ?_ hB
      gcongr
      exact (abs_part_le b _).trans (ha.1.norm_le h hij σ)
    have h2 := integral_mono (μ := ν.toMeasure)
      (((continuous_signal i j ν R (List.ofFn a) b c).pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (integrable_const 1) h1
    simpa using h2
  · rintro x _ ⟨a,b,ha,rfl⟩ y
    refine ⟨_,b,ha.push (θ := (y + ·)) (isometry_add_left y),?_⟩
    funext σ
    rw [← push_ofFn,value_push]
    rfl
  · rintro x _ ⟨a,b,ha,rfl⟩ m _ d
    refine ⟨_,b,ha.push (m.mirror_isometry d),?_⟩
    funext σ
    rw [← push_ofFn,value_push]
    rfl

/-- The reflected covariance of the two parts add up to the centered reflected square. -/
theorem echo_center (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (W : List Atom)
    (m : Normal) (u : ℤ) :
    echo ν m u (fun σ => value i j ν R W σ - (mean i j ν R W : ℂ)) =
      m.reflectedCov ν.toMeasure u (fun σ => part true (value i j ν R W σ)) +
        m.reflectedCov ν.toMeasure u (fun σ => part false (value i j ν R W σ)) := by
  have hc : Continuous fun σ => value i j ν R W σ - (mean i j ν R W : ℂ) :=
    (continuous_value i j ν R W).sub continuous_const
  obtain ⟨h1,h2⟩ := integral_part h hij R W
  have ht := m.mirror_preserving (Growth.reflected h).1 u
  have h3 : (∫ σ, (value i j ν R W (σ ∘ m.mirror u)).re ∂ν.toMeasure) = mean i j ν R W :=
    (Growth.integral_preserving ht (Complex.continuous_re.comp
      (continuous_value i j ν R W))).trans h1
  have h4 : (∫ σ, (value i j ν R W (σ ∘ m.mirror u)).im ∂ν.toMeasure) = 0 :=
    (Growth.integral_preserving ht (Complex.continuous_im.comp
      (continuous_value i j ν R W))).trans h2
  rw [echo,complex_split ν hc (complex_continuous hc m u)]
  simp only [Normal.reflectedCov,Normal.reflect,covariance,part,ite_true,Bool.false_eq_true,ite_false,
    h1,h2,h3,h4,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]

/-- One part has a smaller reflected covariance than the reflected square of the word. -/
theorem reflectedCov_le_echo (h : Threshold.BoundaryState β ν) {W : List Atom} {m : Normal} {u : ℤ}
    (hs : (∀ d ∈ W, ∀ y ∈ d.region, m.ht y ≤ u) ∨ ∀ d ∈ W, ∀ y ∈ d.region, u ≤ m.ht y) (b : Bool) :
    m.reflectedCov ν.toMeasure u (fun σ => part b (value i j ν R W σ)) ≤
      echo ν m u (value i j ν R W) := by
  classical
  have hr := (Growth.reflected h).1
  have hv := continuous_value i j ν R W
  have ht := m.mirror_preserving hr u
  let A : Set Site := {y | ∃ d ∈ W, y ∈ d.region}
  have hA : A.Finite := by
    refine (W.toFinset.biUnion fun d => d.region).finite_toSet.subset fun y hy => ?_
    obtain ⟨d,hd,hy⟩ := hy
    exact Finset.mem_biUnion.mpr ⟨d,List.mem_toFinset.mpr hd,hy⟩
  have hAs : A ⊆ {y | m.ht y ≤ u} ∨ A ⊆ {y | u ≤ m.ht y} := by
    rcases hs with hs | hs
    · exact .inl fun y ⟨d,hd,hy⟩ => hs d hd y hy
    · exact .inr fun y ⟨d,hd,hy⟩ => hs d hd y hy
  have h1 (b : Bool) : 0 ≤ ∫ σ, part b (value i j ν R W σ) *
      part b (value i j ν R W (σ ∘ m.mirror u)) ∂ν.toMeasure := by
    have h2 := complex_nonneg (F := fun σ => ((part b (value i j ν R W σ) : ℝ) : ℂ)) hr m hA hAs
      (Complex.continuous_ofReal.comp ((continuous_part b).comp hv)) fun σ σ' he => by
        rw [value_congr fun d hd y hy => he ⟨d,hd,hy⟩]
    simpa only [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re] using h2
  have h3 : echo ν m u (value i j ν R W) = (∫ σ, part true (value i j ν R W σ) *
      part true (value i j ν R W (σ ∘ m.mirror u)) ∂ν.toMeasure) +
        ∫ σ, part false (value i j ν R W σ) *
          part false (value i j ν R W (σ ∘ m.mirror u)) ∂ν.toMeasure :=
    complex_split ν hv (complex_continuous hv m u)
  have hL (b : Bool) : MemLp (fun σ => part b (value i j ν R W σ)) 2 ν.toMeasure := by
    simpa only [one_mul] using square_part i j ν R W b 1
  have h4 : m.reflectedCov ν.toMeasure u (fun σ => part b (value i j ν R W σ)) ≤
      ∫ σ, part b (value i j ν R W σ) * part b (value i j ν R W (σ ∘ m.mirror u)) ∂ν.toMeasure := by
    rw [Normal.reflectedCov,covariance_eq_sub (hL b) (m.mem_reflect hr u (hL b))]
    have h5 : (∫ σ, m.reflect u (fun σ => part b (value i j ν R W σ)) σ ∂ν.toMeasure) =
        ∫ σ, part b (value i j ν R W σ) ∂ν.toMeasure :=
      Growth.integral_preserving ht ((continuous_part b).comp hv)
    rw [h5]
    exact sub_le_self _ (mul_self_nonneg _)
  rw [h3]
  cases b
  · linarith [h1 true]
  · linarith [h1 false]

theorem reflectedCov_scale (m : Normal) (u : ℤ) (F : SpinConfiguration N → ℝ) :
    m.reflectedCov ν.toMeasure u (fun σ => c * F σ) = c ^ 2 * m.reflectedCov ν.toMeasure u F := by
  have h1 : m.reflect u (fun σ => c * F σ) = fun σ => c * m.reflect u F σ := rfl
  rw [Normal.reflectedCov,Normal.reflectedCov,h1,covariance_const_mul_left,covariance_const_mul_right]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
