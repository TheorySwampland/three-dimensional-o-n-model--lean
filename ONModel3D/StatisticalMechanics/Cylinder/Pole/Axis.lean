module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Upper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! An upper estimate at one fixed nonzero axial frequency for a converging family of
spin spectra. Only the limiting spectrum needs a Newton coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole

open Filter MeasureTheory Stiffness Stiffness.Continuity
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {ι : Type*} {l : Filter ι} {ν : ι → ProbabilityMeasure (SpinConfiguration N)}
  {ν₀ : ProbabilityMeasure (SpinConfiguration N)} {u : SpinSpace N}
  {F : ι → Momentum → ℂ} {F₀ : Momentum → ℂ} {A : ℝ}

private theorem far_bound
    (hr : ∀ᶠ i in l, IsReflectionPositiveState (ν i).toMeasure)
    (hF : ∀ᶠ i in l, HasSymbol (spinKernel (ν i) u u) 0 (F i))
    (hc : Converges l (fun i => spinKernel (ν i) u u) (spinKernel ν₀ u u) F F₀)
    {M : ℝ} (hM : ∀ k : Momentum, (∀ i, 0 ≤ k i ∧ k i ≤ 1) → (∃ i, 1 / 2 ≤ k i) →
      (F₀ k).re ≤ M)
    {p : Momentum} (hp : p ∈ interior zone) (h0 : ∀ i, 0 < |p i|) (h1 : ∃ i, 1 ≤ |p i|) :
    ∀ᶠ i in l, (F i p).re < M + 1 := by
  let b (i : Fin 3) := min 1 |p i|
  have hb (i) : 0 < b i := lt_min one_pos (h0 i)
  obtain ⟨j,hj⟩ := h1
  refine spin_far_lt hr hF hc hM (a := fun i => b i / 2) (b := b) hp
    (fun i => (half_pos (hb i)).le) (fun i => half_lt_self (hb i))
    (fun _ => min_le_left _ _) (fun _ => min_le_right _ _) ⟨j,?_⟩
  rw [show b j = 1 from min_eq_left hj]

private theorem spread_axis
    (hr : ∀ᶠ i in l, IsReflectionPositiveState (ν i).toMeasure)
    (hF : ∀ᶠ i in l, HasSymbol (spinKernel (ν i) u u) 0 (F i))
    (hc : Converges l (fun i => spinKernel (ν i) u u) (spinKernel ν₀ u u) F F₀)
    (hF₀ : HasSymbol (spinKernel ν₀ u u) 0 F₀)
    {M : ℝ} (hM : ∀ k : Momentum, (∀ i, 0 ≤ k i ∧ k i ≤ 1) → (∃ i, 1 / 2 ≤ k i) →
      (F₀ k).re ≤ M) {s : ℝ} (hs : 0 < s) (hs1 : 3 * s ≤ 1) :
    ∀ᶠ i in l, (F i ![0,s,0]).re < (F₀ ![0,s,0]).re + (3 * M + 5) := by
  have hπ := Real.two_le_pi
  have hax : (![0,s,0] : Momentum) ∈ interior zone := mem_interior
    (by simp [Real.pi_pos]) (by rw [abs_of_pos hs]; linarith) (by simp [Real.pi_pos])
  have hloc := (symbol_continuousAt hF₀ hax (ne_zero_of_coord 1 hs.ne')).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ one_pos))
  obtain ⟨r,hr0,hrb⟩ := Metric.eventually_nhds_iff.mp hloc
  let x := min (r / 4) (s / 4)
  let y := s - 2 * x
  have hx : 0 < x := by unfold x; positivity
  have hx1 : 4 * x ≤ s := by linarith [show x ≤ s / 4 from min_le_right _ _]
  have hx2 : 4 * x ≤ r := by linarith [show x ≤ r / 4 from min_le_left _ _]
  have hsum : x + y + x = s := by unfold y; ring
  have hy : 0 < y := by linarith
  have hclose (k : Momentum) (hk : k ∈ openBox ![0,y - x,0] ![x,y,x]) :
      (F₀ k).re ≤ (F₀ ![0,s,0]).re + 1 := by
    have h0 : 0 < k 0 ∧ k 0 < x := hk 0
    have h1 : y - x < k 1 ∧ k 1 < y := hk 1
    have h2 : 0 < k 2 ∧ k 2 < x := hk 2
    refine le_of_lt (hrb (y := k) ?_)
    rw [dist_eq_norm,pi_norm_lt_iff hr0]
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    exact forall_three (show |k 0 - 0| < r from abs_lt.mpr ⟨by linarith,by linarith⟩)
      (show |k 1 - s| < r from abs_lt.mpr ⟨by linarith,by linarith⟩)
      (show |k 2 - 0| < r from abs_lt.mpr ⟨by linarith,by linarith⟩)
  have hnear := spin_point_lt hr hF hc (p := ![x,y,x])
    (mem_interior (by rw [abs_of_pos hx]; linarith) (by rw [abs_of_pos hy]; linarith)
      (by rw [abs_of_pos hx]; linarith))
    (forall_three le_rfl (show 0 ≤ y - x by linarith) le_rfl)
    (forall_three hx (sub_lt_self y hx) hx)
    (forall_three (show x ≤ 1 by linarith) (show y ≤ 1 by linarith) (show x ≤ 1 by linarith))
    (forall_three (le_abs_self x) (le_abs_self y) (le_abs_self x)) hclose one_pos
  have hfar {p : Momentum} := far_bound hr hF hc hM (p := p)
  have e₁ := hfar (p := ![x - Real.pi,y - Real.pi,x])
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (by rw [abs_of_pos hx]; linarith))
    (forall_three (abs_pos.mpr (by linarith : x - Real.pi ≠ 0))
      (abs_pos.mpr (by linarith : y - Real.pi ≠ 0)) (abs_pos.mpr hx.ne'))
    ⟨0,le_abs.mpr (.inr (show 1 ≤ -(x - Real.pi) by linarith))⟩
  have e₂ := hfar (p := ![-x,2 * x + y - Real.pi,x - Real.pi])
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩))
    (forall_three (abs_pos.mpr (neg_ne_zero.mpr hx.ne'))
      (abs_pos.mpr (by linarith : 2 * x + y - Real.pi ≠ 0))
      (abs_pos.mpr (by linarith : x - Real.pi ≠ 0)))
    ⟨2,le_abs.mpr (.inr (show 1 ≤ -(x - Real.pi) by linarith))⟩
  have e₃ := hfar (p := ![-x + Real.pi,2 * x + y - Real.pi + Real.pi,x - Real.pi])
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩))
    (forall_three (abs_pos.mpr (by linarith : -x + Real.pi ≠ 0))
      (abs_pos.mpr (by linarith : 2 * x + y - Real.pi + Real.pi ≠ 0))
      (abs_pos.mpr (by linarith : x - Real.pi ≠ 0)))
    ⟨2,le_abs.mpr (.inr (show 1 ≤ -(x - Real.pi) by linarith))⟩
  filter_upwards [hr,hF,hnear,e₁,e₂,e₃] with i hri hFi hn h₁ h₂ h₃
  have hsp := spin_spread hri hFi hx hy hx (by rwa [hsum])
  rw [hsum] at hsp
  linarith only [hsp,hn,h₁,h₂,h₃]

/-- One small fixed frequency gives the required bound for all sufficiently late spectra. -/
theorem axis_upper
    (hr : ∀ᶠ i in l, IsReflectionPositiveState (ν i).toMeasure)
    (hF : ∀ᶠ i in l, HasSymbol (spinKernel (ν i) u u) 0 (F i))
    (hc : Converges l (fun i => spinKernel (ν i) u u) (spinKernel ν₀ u u) F F₀)
    (hF₀ : HasSymbol (spinKernel ν₀ u u) 0 F₀)
    (hA : Tendsto (fun k => momentumSq k * F₀ k) (𝓝[≠] 0) (𝓝 (A : ℂ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s < Real.pi ∧
      ∀ᶠ i in l, 2 * (1 - Real.cos s) * (F i ![0,s,0]).re < A + ε := by
  obtain ⟨M₀,hM₀⟩ := symbol_bounded hF₀
  let M := max M₀ 0
  have hM (k : Momentum) (h1 : ∀ i, 0 ≤ k i ∧ k i ≤ 1) (h2 : ∃ i, 1 / 2 ≤ k i) :
      (F₀ k).re ≤ M := (hM₀ k h1 h2).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  obtain ⟨r,hr0,hrb⟩ := pole_upper hA (half_pos hε)
  let s := min (r/2) (min (1/3) (ε/2/(3*M+5)))
  have hs : 0 < s := by unfold s; positivity
  have hsr : s < r := (min_le_left _ _).trans_lt (half_lt_self hr0)
  have hs1 : 3 * s ≤ 1 := by
    linarith [show s ≤ 1/3 from (min_le_right _ _).trans (min_le_left _ _)]
  have hπ : s < Real.pi := by linarith [Real.two_le_pi]
  have hs2 : s ^ 2 * (3*M+5) ≤ ε/2 := by
    rw [← le_div_iff₀ (by positivity)]
    exact (show s ^ 2 ≤ s by nlinarith).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h0 : (![0,s,0] : Momentum) ≠ 0 := ne_zero_of_coord 1 hs.ne'
  have hax := hrb ![0,s,0] h0
    (forall_three (show |(0 : ℝ)| < r by rwa [abs_zero]) (show |s| < r by rwa [abs_of_pos hs])
      (show |(0 : ℝ)| < r by rwa [abs_zero]))
  rw [momentumSq_vector,zero_pow two_ne_zero,zero_add,add_zero] at hax
  refine ⟨s,hs,hπ,?_⟩
  filter_upwards [hr,hF,spread_axis hr hF hc hF₀ hM hs hs1] with i hri hFi hi
  have hn := spin_nonneg hri hFi (mem_interior (by simp [Real.pi_pos])
    (by rwa [abs_of_pos hs]) (by simp [Real.pi_pos])) h0
  refine (mul_le_mul_of_nonneg_right
    (show 2 * (1 - Real.cos s) ≤ s ^ 2 by linarith [Real.one_sub_sq_div_two_le_cos (x := s)]) hn
    ).trans_lt ?_
  linarith only [mul_lt_mul_of_pos_left hi (pow_pos hs 2),hs2,hax]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole
end
