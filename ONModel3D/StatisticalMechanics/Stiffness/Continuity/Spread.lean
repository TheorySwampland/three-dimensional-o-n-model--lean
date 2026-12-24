module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Component

/-! The amplitude of a spin component bounds its spectrum on a coordinate
axis. Three face-diagonal moves carry this bound to momenta with no vanishing
coordinate, at the cost of values near the half-period points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {u : SpinSpace N}
  {F : Momentum → ℂ} {K : Site → ℝ}

theorem symbol_continuousAt (hF : HasSymbol K 0 F) {k : Momentum} (hk : k ∈ interior zone)
    (h0 : k ≠ 0) : ContinuousAt (fun k => (F k).re) k :=
  Complex.continuous_re.continuousAt.comp
    (hF.2.1.continuousAt ((isOpen_interior.sdiff isClosed_singleton).mem_nhds ⟨hk,h0⟩))

/-- A bound along a path from positive times extends to its starting point. -/
theorem le_of_path (hF : HasSymbol K 0 F) {f : ℝ → Momentum} (hf : Continuous f)
    (hk : f 0 ∈ interior zone) (h0 : f 0 ≠ 0) {B : ℝ}
    (h : ∀ᶠ d in 𝓝[>] (0:ℝ), (F (f d)).re ≤ B) : (F (f 0)).re ≤ B := by
  have hc : Tendsto (fun d => (F (f d)).re) (𝓝[>] (0:ℝ)) (𝓝 (F (f 0)).re) :=
    ((symbol_continuousAt hF hk h0).comp hf.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hc h

theorem continuous_vector {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous fun d => (![f d,g d,h d] : Momentum) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

section Step

variable (hr : IsReflectionPositiveState ν.toMeasure) (hF : HasSymbol (spinKernel ν u u) 0 F)
  {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h1 : 3 * (x + y + z) ≤ 1)
include hr hF hx hy hz h1

private theorem step_one : (F ![0,x + y + z,0]).re ≤
    (F ![0,x + y,z]).re + (F ![0,x + y - Real.pi,z - Real.pi]).re := by
  have hp := Real.two_le_pi
  have h := le_of_path hF (f := fun d => ![0,x + y + z - d,d])
    (B := (F ![0,x + y,z]).re + (F ![0,x + y - Real.pi,z - Real.pi]).re)
    (continuous_vector continuous_const (continuous_const.sub continuous_id) continuous_id)
    (mem_interior (by simp [Real.pi_pos]) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (by simp [Real.pi_pos])) (ne_zero_of_coord 1 (by simp; linarith)) ?_
  · simpa using h
  filter_upwards [Ioo_mem_nhdsGT (lt_min hx hz)] with d ⟨hd,hm⟩
  have hdx := hm.trans_le (min_le_left _ _)
  have hdz := hm.trans_le (min_le_right _ _)
  refine spin_diagonal hr hF (i := 1) (j := 2) (l := 0) (by decide) (by decide) (by decide)
    (k := ![0,x + y,z]) (q := ![0,x + y - Real.pi,z - Real.pi])
    (q' := ![0,x + y + z - d - Real.pi,d - Real.pi])
    (mem_interior (by simp [Real.pi_pos]) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩)) (ne_zero_of_coord 2 hz.ne')
    (mem_interior (by simp [Real.pi_pos]) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩)) (ne_zero_of_coord 2 hd.ne')
    (mem_interior (by simp [Real.pi_pos]) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩))
    (ne_zero_of_coord 2 (show z - Real.pi ≠ 0 by linarith))
    (mem_interior (by simp [Real.pi_pos]) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩))
    (ne_zero_of_coord 2 (show d - Real.pi ≠ 0 by linarith))
    ⟨rfl,fun m hm => ?_⟩ ⟨rfl,fun m hm => ?_⟩ ?_ rfl ?_
  · fin_cases m
    · exact absurd rfl hm
    · exact .inr rfl
    · exact .inr rfl
  · fin_cases m
    · exact absurd rfl hm
    · exact .inr rfl
    · exact .inr rfl
  · change x + y + z - d + d = x + y + z
    ring
  · change Real.cos (x + y + z - d - d) ≤ Real.cos (x + y - z)
    have ha : |x + y + z - d - d| = x + y + z - d - d := abs_of_nonneg (by linarith)
    exact cos_le_of_abs_le (by rw [ha]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
      (by rw [ha]; linarith)

private theorem step_two : (F ![0,x + y,z]).re ≤
    (F ![x,y,z]).re + (F ![x - Real.pi,y - Real.pi,z]).re := by
  have hp := Real.two_le_pi
  have h := le_of_path hF (f := fun d => ![d,x + y - d,z])
    (B := (F ![x,y,z]).re + (F ![x - Real.pi,y - Real.pi,z]).re)
    (continuous_vector continuous_id (continuous_const.sub continuous_id) continuous_const)
    (mem_interior (by simp [Real.pi_pos]) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩)) (ne_zero_of_coord 2 hz.ne') ?_
  · simpa using h
  filter_upwards [Ioo_mem_nhdsGT (lt_min hx hy)] with d ⟨hd,hm⟩
  have hdx := hm.trans_le (min_le_left _ _)
  have hdy := hm.trans_le (min_le_right _ _)
  refine spin_diagonal hr hF (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
    (k := ![x,y,z]) (q := ![x - Real.pi,y - Real.pi,z])
    (q' := ![d - Real.pi,x + y - d - Real.pi,z])
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩)) (ne_zero_of_coord 2 hz.ne')
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩)) (ne_zero_of_coord 2 hz.ne')
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩)) (ne_zero_of_coord 2 hz.ne')
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩)) (ne_zero_of_coord 2 hz.ne')
    ⟨rfl,fun m hm => ?_⟩ ⟨rfl,fun m hm => ?_⟩ ?_ rfl ?_
  · fin_cases m
    · exact .inr rfl
    · exact .inr rfl
    · exact absurd rfl hm
  · fin_cases m
    · exact .inr rfl
    · exact .inr rfl
    · exact absurd rfl hm
  · change d + (x + y - d) = x + y
    ring
  · change Real.cos (d - (x + y - d)) ≤ Real.cos (x - y)
    have ha : |d - (x + y - d)| = x + y - d - d := by
      rw [abs_of_nonpos (by linarith)]
      ring
    exact cos_le_of_abs_le (by rw [ha]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
      (by rw [ha]; linarith)

private theorem step_three : (F ![0,x + y - Real.pi,z - Real.pi]).re ≤
    (F ![-x,2 * x + y - Real.pi,z - Real.pi]).re +
      (F ![-x + Real.pi,2 * x + y - Real.pi + Real.pi,z - Real.pi]).re := by
  have hp := Real.two_le_pi
  have h := le_of_path hF (f := fun d => ![-d,x + y - Real.pi + d,z - Real.pi])
    (B := (F ![-x,2 * x + y - Real.pi,z - Real.pi]).re +
      (F ![-x + Real.pi,2 * x + y - Real.pi + Real.pi,z - Real.pi]).re)
    (continuous_vector continuous_neg (continuous_const.add continuous_id) continuous_const)
    (mem_interior (by simp [Real.pi_pos]) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩))
    (ne_zero_of_coord 2 (show z - Real.pi ≠ 0 by linarith)) ?_
  · simpa using h
  filter_upwards [Ioo_mem_nhdsGT hx] with d ⟨hd,hdx⟩
  have hz0 : z - Real.pi ≠ 0 := by linarith
  refine spin_diagonal hr hF (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
    (k := ![-x,2 * x + y - Real.pi,z - Real.pi])
    (q := ![-x + Real.pi,2 * x + y - Real.pi + Real.pi,z - Real.pi])
    (q' := ![-d + Real.pi,x + y - Real.pi + d + Real.pi,z - Real.pi])
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩)) (ne_zero_of_coord 2 hz0)
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩)) (ne_zero_of_coord 2 hz0)
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩)) (ne_zero_of_coord 2 hz0)
    (mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩)) (ne_zero_of_coord 2 hz0)
    ⟨rfl,fun m hm => ?_⟩ ⟨rfl,fun m hm => ?_⟩ ?_ rfl ?_
  · fin_cases m
    · exact .inl rfl
    · exact .inl rfl
    · exact absurd rfl hm
  · fin_cases m
    · exact .inl rfl
    · exact .inl rfl
    · exact absurd rfl hm
  · change -d + (x + y - Real.pi + d) = -x + (2 * x + y - Real.pi)
    ring
  · change Real.cos (-d - (x + y - Real.pi + d)) ≤ Real.cos (-x - (2 * x + y - Real.pi))
    have ha : |-d - (x + y - Real.pi + d)| = -d - (x + y - Real.pi + d) :=
      abs_of_nonneg (by linarith)
    exact cos_le_of_abs_le (by rw [ha]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
      (by rw [ha]; linarith)

/-- The axis value is bounded by one nearby value and three distant ones. -/
theorem spin_spread : (F ![0,x + y + z,0]).re ≤ (F ![x,y,z]).re +
    ((F ![x - Real.pi,y - Real.pi,z]).re + (F ![-x,2 * x + y - Real.pi,z - Real.pi]).re +
      (F ![-x + Real.pi,2 * x + y - Real.pi + Real.pi,z - Real.pi]).re) := by
  linarith [step_one hr hF hx hy hz h1,step_two hr hF hx hy hz h1,step_three hr hF hx hy hz h1]

end Step
end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
