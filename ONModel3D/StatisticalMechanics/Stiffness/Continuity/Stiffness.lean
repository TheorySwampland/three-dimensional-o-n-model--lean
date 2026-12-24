module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Response

/-! Upper semicontinuity of the response coefficient along reflection
positive states whose current and contact kernels converge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {ι : Type*} {l : Filter ι} {β : ι → ℝ} {β₀ : ℝ}
  {ν : ι → ProbabilityMeasure (SpinConfiguration N)}
  {ν₀ : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {ρ : ι → ℝ} {ρ₀ : ℝ}

theorem stiffness_lt (hT : T.adjoint = -T)
    (hr : ∀ᶠ i in l, IsReflectionPositiveState (ν i).toMeasure)
    (hr₀ : IsReflectionPositiveState ν₀.toMeasure)
    (h : ∀ᶠ i in l, HasResponse (β i) (ν i) T T (ρ i)) (h₀ : HasResponse β₀ ν₀ T T ρ₀)
    (hρ : 0 ≤ ρ₀)
    (hp : ∀ j x, Tendsto (fun i => Ward.pairing (β i) (ν i) T T j j x) l
      (𝓝 (Ward.pairing β₀ ν₀ T T j j x)))
    (hc : Tendsto (fun i => Ward.contact (β i) (ν i) T T 0) l (𝓝 (Ward.contact β₀ ν₀ T T 0)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ρ i < ρ₀ + ε := by
  classical
  have hex (i : ι) : ∃ F : (Fin 3 → Momentum → ℂ), HasResponse (β i) (ν i) T T (ρ i) →
      ∀ j, HasSymbol (twist (β i) (ν i) T T j j) 0 (F j) ∧ HasPole (F j) j (ρ i) := by
    by_cases hi : HasResponse (β i) (ν i) T T (ρ i)
    · choose F hF using response_symbol hi
      exact ⟨F,fun _ => hF⟩
    · exact ⟨fun _ _ => 0,fun h => absurd h hi⟩
  choose F hF using hex
  obtain ⟨F₀,hF₀,hP₀⟩ := response_symbol h₀ 0
  have hconv : Converges l (fun i => Ward.pairing (β i) (ν i) T T 0 0)
      (Ward.pairing β₀ ν₀ T T 0 0)
      (fun i k => (Ward.contact (β i) (ν i) T T 0 : ℂ) - F i 0 k)
      (fun k => (Ward.contact β₀ ν₀ T T 0 : ℂ) - F₀ k) := by
    refine ⟨?_,?_,current_density hr₀ hT hF₀,fun k hk h0 => ?_,hp 0⟩
    · filter_upwards [hr,h] with i hri hi
      exact current_density hri hT (hF i hi 0).1
    · filter_upwards [hr,h] with i hri hi k hk h0
      exact current_nonneg hri hT (j := 1) (l := 2) (by decide) (by decide) (by decide)
        (hF i hi 0).1 hk h0
    · exact current_nonneg hr₀ hT (j := 1) (l := 2) (by decide) (by decide) (by decide) hF₀ hk h0
  obtain ⟨r,hr0,hrb⟩ := pole_le hP₀ hρ (show 0 < ε / 4 by positivity)
  obtain ⟨t,ht,htr,ht1⟩ : ∃ t : ℝ, 0 < t ∧ 4 * t < r ∧ 4 * t ≤ 1 :=
    ⟨min (r / 5) (1 / 4),by positivity,by linarith [min_le_left (r / 5) (1 / 4)],
      by linarith [min_le_right (r / 5) (1 / 4)]⟩
  let V := openBox ![0,t,t] ![t,2 * t,2 * t]
  let q := haar.real (point '' V)
  have hq : 0 ≤ q := measureReal_nonneg
  let W := Ward.pairing β₀ ν₀ T T 0 0 0 + Ward.pairing β₀ ν₀ T T 1 1 0
  let B := (|W| + 1) / q + 1
  have hB : 0 < B := by positivity
  have hsin : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
  let a := 24 / Real.sin (t / 2) ^ 2
  have ha : 0 < a := by positivity
  let η := min (t / 4) (ε / 4 / (a * B))
  have hη : 0 < η := by positivity
  have hηt : η ≤ t / 4 := min_le_left _ _
  have hrate : 24 * η / Real.sin (t / 2) ^ 2 * B ≤ ε / 4 := by
    have he : 24 * η / Real.sin (t / 2) ^ 2 * B = η * (a * B) := by
      unfold a
      ring
    rw [he,← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have hload : ∀ᶠ i in l, load (β i) (ν i) T V ≤ B := by
    have hw := (hp 0 0).add (hp 1 0)
    filter_upwards [hw.eventually_le_const (show W < |W| + 1 by linarith [le_abs_self W])] with i hi
    change _ / q + 1 ≤ (|W| + 1) / q + 1
    gcongr
  have hbox : ∀ᶠ i in l, ∀ k ∈ openBox ![0,3 * t,2 * t] ![η,4 * t,3 * t],
      ((Ward.contact (β i) (ν i) T T 0 : ℂ) - F i 0 k).re ≤
        Ward.contact (β i) (ν i) T T 0 + ε / 4 - ρ i := by
    filter_upwards [hr,h,hload] with i hri hi hl k hk
    have hb := response_box hri hT (hF i hi 0).1 (hF i hi 0).2 (hF i hi 1).1 ht ht1 hηt hk
    have hm : 24 * η / Real.sin (t / 2) ^ 2 * load (β i) (ν i) T V ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left hl (by positivity)).trans hrate
    rw [Complex.sub_re,Complex.ofReal_re]
    linarith
  have hsub : openBox ![0,3 * t,2 * t] ![η,4 * t,3 * t] ⊆ interior zone :=
    openBox_interior (forall_three (le_refl (0:ℝ)) (show 0 ≤ 3 * t by linarith)
      (show 0 ≤ 2 * t by linarith)) (forall_three (show η ≤ 1 by linarith)
        (show 4 * t ≤ 1 from ht1) (show 3 * t ≤ 1 by linarith))
  have hlim := hconv.eventually_gt (isOpen_openBox _ _)
    (openBox_nonempty (forall_three (show 0 < η from hη) (show 3 * t < 4 * t by linarith)
      (show 2 * t < 3 * t by linarith))) hsub (B := Ward.contact β₀ ν₀ T T 0 - (ρ₀ + ε / 4))
    (fun k hk => by
      have k0 : 0 < k 0 ∧ k 0 < η := hk 0
      have k1 : 3 * t < k 1 ∧ k 1 < 4 * t := hk 1
      have k2 : 2 * t < k 2 ∧ k 2 < 3 * t := hk 2
      have hb := hrb k (ne_zero_of_coord 0 k0.1.ne')
        (forall_three (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
          (abs_lt.mpr ⟨by linarith,by linarith⟩))
      rw [Complex.sub_re,Complex.ofReal_re]
      linarith) hbox (show 0 < ε / 4 by positivity)
  filter_upwards [hlim,hc.eventually_lt_const (show Ward.contact β₀ ν₀ T T 0 <
    Ward.contact β₀ ν₀ T T 0 + ε / 4 by linarith)] with i h1 h2
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
