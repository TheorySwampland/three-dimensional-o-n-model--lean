module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Tail.Moment
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Exponential summability along a vertical segment

Choose one common radius on the compact segment. Advance by less than
half of it each time. The positive cosh moment gives summability on the
larger disk, so the identity theorem identifies the translated germ
for the next step.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Tail

open Complex MeasureTheory Filter Metric Set
open scoped Topology ComplexOrder ENNReal

variable {a : ℕ → ℂ} {F : ℂ → ℂ} {r h t b : ℝ} {U : Set ℂ}

/-- A summable reweighting whose germ is a vertical translate of F. -/
def AtHeight (a : ℕ → ℂ) (F : ℂ → ℂ) (t : ℝ) : Prop :=
  Summable (tilt a t) ∧ ∀ᶠ q : ℝ in 𝓝 0, F (q + (t:ℂ)*I) = wave (tilt a t) q

theorem zero_height (ha : Summable a) (he : ∀ᶠ q : ℝ in 𝓝 0, F q = wave a q) :
    AtHeight a F 0 := by
  simpa [AtHeight] using And.intro ha he

theorem disk_eq (hf : DifferentiableOn ℂ F (ball 0 r))
    (he : ∀ᶠ q : ℝ in 𝓝 0, F q = wave a q)
    (ha : Summable (tilt a h)) (hh : 0 < h) (hr : h ≤ r) :
    EqOn F (wave a) (ball 0 h) := by
  have hw : DifferentiableOn ℂ (wave a) (ball 0 h) := by
    refine (wave_diff ha).mono fun z hz => (im_le_norm z).trans_lt ?_
    simpa using hz
  refine ((hf.mono (ball_subset_ball hr)).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_mem_closure
    (hw.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hh) ?_
  have ht : Tendsto (fun q : ℝ => (q:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hq'
  exact ⟨hq, ofReal_ne_zero.mpr (show 0 < q from hq').ne'⟩

theorem advance (hp : ∀ n, 0 ≤ a n)
    (hf : DifferentiableOn ℂ (fun z : ℂ => F (z + (t:ℂ)*I)) (ball 0 r))
    (ht : AtHeight a F t) (hh : 0 < h) (hr : 2*h < r) :
    AtHeight a F (t+h) := by
  have hd (s : ℝ) := disk_summable (s := s) ht.1 (tilt_pos hp t) hf ht.2
  have hsum := hd (s := h) (by rw [abs_of_pos hh]; linarith)
  have hsum₂ := hd (s := 2*h) (by rwa [abs_of_pos (by positivity : 0 < 2*h)])
  have he := disk_eq hf ht.2 hsum₂ (by positivity) hr.le
  refine ⟨by simpa only [tilt_add] using hsum, ?_⟩
  have hc : Continuous (fun q : ℝ => (q:ℂ) + h * I) := by fun_prop
  have hz : (0:ℝ) + (h:ℂ) * I ∈ ball (0:ℂ) (2*h) := by
    rw [ofReal_zero, zero_add, mem_ball, dist_zero_right, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hh.le]
    linarith
  filter_upwards [(hc.tendsto 0).eventually (isOpen_ball.eventually_mem hz)] with q hq
  rw [← tilt_add, wave_tilt (tilt a t), ← he hq, ofReal_add]
  congr 1
  ring

theorem disk_radius (hu : IsOpen U) (hs : ∀ t ∈ Icc 0 b, (t:ℂ) * I ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc 0 b, ∀ z ∈ ball (0:ℂ) r, z + t * I ∈ U := by
  have hc : Continuous (fun p : ℂ × ℝ => p.1 + p.2 * I) := by fun_prop
  have h : ∀ᶠ z in 𝓝 (0:ℂ), ∀ t ∈ Icc 0 b, z + t * I ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (hc.tendsto (0,t)).eventually (hu.eventually_mem ?_)
    simpa using hs t ht
  obtain ⟨r,hr,hsub⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨r,hr,fun t ht _ hz => hsub hz t ht⟩

theorem segment (ha : Summable a) (hp : ∀ n, 0 ≤ a n)
    (hu : IsOpen U) (hs : ∀ t ∈ Icc 0 b, (t:ℂ) * I ∈ U)
    (hf : DifferentiableOn ℂ F U) (he : ∀ᶠ q : ℝ in 𝓝 0, F q = wave a q)
    {s : ℝ} (h₀ : 0 < s) (h₁ : s ≤ b) : AtHeight a F s := by
  obtain ⟨r,hr,hd⟩ := disk_radius hu hs
  obtain ⟨N,hN⟩ := exists_nat_gt (2*s/r)
  have hN' : (0:ℝ) < N := lt_trans (by positivity) hN
  let h := s / N
  have hh : 0 < h := div_pos h₀ hN'
  have hl : 2*h < r := by
    rw [show 2*h = 2*s/N from (mul_div_assoc _ _ _).symm, div_lt_iff₀ hN', mul_comm r]
    exact (div_lt_iff₀ hr).mp hN
  have hend : (N:ℝ) * h = s := mul_div_cancel₀ _ hN'.ne'
  have hstep (k : ℕ) (hk : k ≤ N) : AtHeight a F (k*h) := by
    induction k with
    | zero => simpa only [Nat.cast_zero, zero_mul] using (zero_height ha he)
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      have hmem : (k:ℝ)*h ∈ Icc 0 b := by
        refine ⟨by positivity, le_trans ?_ h₁⟩
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk') hh.le).trans_eq hend
      rw [Nat.cast_succ, add_mul, one_mul]
      exact advance hp (hf.fun_comp (f := fun z : ℂ => z + ((k*h:ℝ):ℂ)*I) (by fun_prop)
        (hd _ hmem)) (ih hk') hh hl
  exact hend ▸ hstep N le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Tail
end
