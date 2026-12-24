module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Upper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Upper semicontinuity of the Newton coefficient. The coefficient is below
the spectrum at a point close to a coordinate axis, up to values near the
half-period points that are damped by the squared momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

private theorem slope_tendsto (B : ℝ) :
    Tendsto (fun q : ℝ => (1 + 2 * q) ^ 2 / (1 - q) ^ 2 * B) (𝓝[>] 0) (𝓝 B) := by
  have h : ContinuousAt (fun q : ℝ => (1 + 2 * q) ^ 2 / (1 - q) ^ 2 * B) 0 := by
    refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ (by norm_num)) continuousAt_const
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousAt
    · exact ((continuous_const.sub continuous_id).pow 2).continuousAt
  have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using ht

/-- The Newton bound on a small box close to the coordinate axis. -/
private theorem near_bound {F₀ : Momentum → ℂ} {C q x y r : ℝ}
    (hn : ∀ k ∈ interior zone, k ≠ 0 → 0 ≤ (F₀ k).re) (hq1 : q < 1 / 2)
    (hy0 : 0 < y) (hyr : y < r) (hx : x < y ∧ y ≤ 1 ∧ 0 < x)
    (hrb : ∀ k : Momentum, k ≠ 0 → (∀ i, |k i| < r) → momentumSq k * (F₀ k).re ≤ C)
    {k : Momentum} (hk : k ∈ openBox ![x / 2,(1 - q) * y,x / 2] ![x,y,x]) :
    (F₀ k).re ≤ C / ((1 - q) ^ 2 * y ^ 2) := by
  obtain ⟨hxy,hy1,hx0⟩ := hx
  have h0 : x / 2 < k 0 ∧ k 0 < x := hk 0
  have h1 : (1 - q) * y < k 1 ∧ k 1 < y := hk 1
  have h2 : x / 2 < k 2 ∧ k 2 < x := hk 2
  have hk0 : k ≠ 0 := ne_zero_of_coord 0 (by linarith)
  have hd : 0 < (1 - q) * y := mul_pos (by linarith) hy0
  have hb := hrb k hk0 (forall_three (abs_lt.mpr ⟨by linarith,by linarith⟩)
    (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩))
  have hm : (1 - q) ^ 2 * y ^ 2 ≤ momentumSq k := by
    rw [momentumSq,Fin.sum_univ_three]
    nlinarith [sq_nonneg (k 0),sq_nonneg (k 2)]
  have hi : k ∈ interior zone := by
    rw [interior_zone]
    have hp := Real.two_le_pi
    exact forall_three ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
      ⟨by linarith,by linarith⟩
  rw [le_div_iff₀ (by rw [← mul_pow]; positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right hm (hn k hi hk0)).trans hb

variable {N : ℕ+} {ι : Type*} {l : Filter ι} {ν : ι → ProbabilityMeasure (SpinConfiguration N)}
  {ν₀ : ProbabilityMeasure (SpinConfiguration N)} {u : SpinSpace N}
  {F : ι → Momentum → ℂ} {F₀ : Momentum → ℂ} {A : ι → ℝ} {A₀ : ℝ}

theorem amplitude_lt (hr : ∀ᶠ i in l, IsReflectionPositiveState (ν i).toMeasure)
    (hF : ∀ᶠ i in l, HasSymbol (spinKernel (ν i) u u) 0 (F i))
    (hp : ∀ᶠ i in l, Tendsto (fun k => momentumSq k * F i k) (𝓝[≠] 0) (𝓝 (A i : ℂ)))
    (hc : Converges l (fun i => spinKernel (ν i) u u) (spinKernel ν₀ u u) F F₀)
    (hF₀ : HasSymbol (spinKernel ν₀ u u) 0 F₀)
    (hp₀ : Tendsto (fun k => momentumSq k * F₀ k) (𝓝[≠] 0) (𝓝 (A₀ : ℂ))) (hA : 0 ≤ A₀)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, A i < A₀ + ε := by
  obtain ⟨M₀,hM₀⟩ := symbol_bounded hF₀
  let M := max M₀ 0
  have hM (k : Momentum) (h1 : ∀ i, 0 ≤ k i ∧ k i ≤ 1) (h2 : ∃ i, 1 / 2 ≤ k i) :
      (F₀ k).re ≤ M := (hM₀ k h1 h2).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  obtain ⟨r,hr0,hrb⟩ := pole_upper hp₀ (show 0 < ε / 4 by positivity)
  obtain ⟨q,hq,hq0,hq1⟩ := (((slope_tendsto (A₀ + ε / 4)).eventually_lt_const
    (show A₀ + ε / 4 < A₀ + ε / 2 by linarith)).and
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 2 by norm_num))).exists
  obtain ⟨y,hy0,hy1,hy2,hy3⟩ : ∃ y : ℝ, 0 < y ∧ y < r ∧ y ≤ 1 / 6 ∧ y * (16 * (M + 1)) ≤ ε / 2 := by
    refine ⟨min (r / 2) (min (1 / 6) (ε / 2 / (16 * (M + 1)))),by positivity,?_,?_,?_⟩
    · exact (min_le_left _ _).trans_lt (by linarith)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀ (by positivity)]
      exact (min_le_right _ _).trans (min_le_right _ _)
  let x := q * y
  have hx0 : 0 < x := mul_pos hq0 hy0
  have hxy : x < y / 2 := by
    change q * y < y / 2
    nlinarith
  let s := x + y + x
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = (1 + 2 * q) ^ 2 * y ^ 2 := by
    change (q * y + y + q * y) ^ 2 = _
    ring
  have hs1 : 3 * (x + y + x) ≤ 1 := by linarith
  have hpi := Real.two_le_pi
  let B := (A₀ + ε / 4) / ((1 - q) ^ 2 * y ^ 2)
  have e₁ := spin_point_lt hr hF hc (p := ![x,y,x]) (a := ![x / 2,(1 - q) * y,x / 2])
    (b := ![x,y,x]) (B := B)
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩))
    (forall_three (show 0 ≤ x / 2 by positivity) (mul_nonneg (by linarith) hy0.le)
      (show 0 ≤ x / 2 by positivity))
    (forall_three (show x / 2 < x by linarith) (show (1 - q) * y < y by nlinarith)
      (show x / 2 < x by linarith))
    (forall_three (show x ≤ 1 by linarith) (show y ≤ 1 by linarith) (show x ≤ 1 by linarith))
    (forall_three (le_abs_self x) (le_abs_self y) (le_abs_self x))
    (fun k hk => near_bound hc.nonneg_limit hq1 hy0 hy1
      ⟨by linarith,by linarith,hx0⟩ hrb hk) one_pos
  have e₂ := spin_far_lt hr hF hc hM (p := ![x - Real.pi,y - Real.pi,x]) (a := ![1/2,1/2,x / 2])
    (b := ![1,1,x])
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩))
    (forall_three (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show 0 ≤ x / 2 by positivity))
    (forall_three (show (1/2 : ℝ) < 1 by norm_num) (show (1/2 : ℝ) < 1 by norm_num)
      (show x / 2 < x by linarith))
    (forall_three (le_refl (1:ℝ)) (le_refl (1:ℝ)) (show x ≤ 1 by linarith))
    (forall_three (le_abs.mpr (.inr (show 1 ≤ -(x - Real.pi) by linarith)))
      (le_abs.mpr (.inr (show 1 ≤ -(y - Real.pi) by linarith))) (le_abs_self x))
    ⟨0,le_refl (1/2 : ℝ)⟩
  have e₃ := spin_far_lt hr hF hc hM (p := ![-x,2 * x + y - Real.pi,x - Real.pi])
    (a := ![x / 2,1/2,1/2]) (b := ![x,1,1])
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩))
    (forall_three (show 0 ≤ x / 2 by positivity) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num))
    (forall_three (show x / 2 < x by linarith) (show (1/2 : ℝ) < 1 by norm_num)
      (show (1/2 : ℝ) < 1 by norm_num))
    (forall_three (show x ≤ 1 by linarith) (le_refl (1:ℝ)) (le_refl (1:ℝ)))
    (forall_three (le_abs.mpr (.inr (show x ≤ - -x by linarith)))
      (le_abs.mpr (.inr (show 1 ≤ -(2 * x + y - Real.pi) by linarith)))
      (le_abs.mpr (.inr (show 1 ≤ -(x - Real.pi) by linarith))))
    ⟨1,le_refl (1/2 : ℝ)⟩
  have e₄ := spin_far_lt hr hF hc hM
    (p := ![-x + Real.pi,2 * x + y - Real.pi + Real.pi,x - Real.pi])
    (a := ![1/2,x / 2,1/2]) (b := ![1,x,1])
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩))
    (forall_three (show (0:ℝ) ≤ 1/2 by norm_num) (show 0 ≤ x / 2 by positivity)
      (show (0:ℝ) ≤ 1/2 by norm_num))
    (forall_three (show (1/2 : ℝ) < 1 by norm_num) (show x / 2 < x by linarith)
      (show (1/2 : ℝ) < 1 by norm_num))
    (forall_three (le_refl (1:ℝ)) (show x ≤ 1 by linarith) (le_refl (1:ℝ)))
    (forall_three (le_abs.mpr (.inl (show 1 ≤ -x + Real.pi by linarith)))
      (le_abs.mpr (.inl (show x ≤ 2 * x + y - Real.pi + Real.pi by linarith)))
      (le_abs.mpr (.inr (show 1 ≤ -(x - Real.pi) by linarith))))
    ⟨0,le_refl (1/2 : ℝ)⟩
  filter_upwards [hr,hF,hp,e₁,e₂,e₃,e₄] with i hri hFi hpi' h₁ h₂ h₃ h₄
  have ha := pole_axis hri hFi hpi' hs0 (by linarith : s < Real.pi)
  have hsp := spin_spread hri hFi hx0 hy0 hx0 hs1
  have hsm : (![0,s,0] : Momentum) ∈ interior zone := mem_interior (by simp [Real.pi_pos])
    (abs_lt.mpr ⟨by linarith,by linarith⟩) (by simp [Real.pi_pos])
  have hn := spin_nonneg hri hFi hsm (ne_zero_of_coord 1 hs0.ne')
  have hcos : 2 * (1 - Real.cos s) ≤ s ^ 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := s)]
  have hlt : (F i ![0,s,0]).re < B + 4 * (M + 1) := by
    change (F i ![0,x + y + x,0]).re < _
    linarith
  have hsB : s ^ 2 * B = (1 + 2 * q) ^ 2 / (1 - q) ^ 2 * (A₀ + ε / 4) := by
    have hq' : 1 - q ≠ 0 := by linarith
    rw [hs2]
    unfold B
    field_simp
  have hsM : s ^ 2 * (4 * (M + 1)) ≤ ε / 2 := by
    refine le_trans ?_ hy3
    have hsy : s ^ 2 ≤ 4 * y := by
      have hs2y : s ≤ 2 * y := by
        change x + y + x ≤ 2 * y
        linarith
      nlinarith
    nlinarith
  calc
    A i ≤ 2 * (1 - Real.cos s) * (F i ![0,s,0]).re := ha
    _ ≤ s ^ 2 * (F i ![0,s,0]).re := mul_le_mul_of_nonneg_right hcos hn
    _ < s ^ 2 * (B + 4 * (M + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = s ^ 2 * B + s ^ 2 * (4 * (M + 1)) := by ring
    _ < A₀ + ε := by rw [hsB]; linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
