module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Smooth

/-! The open path series is as smooth in the amplitudes as its source. The
derivative in one amplitude solves the integral equation of the paths with the
differentiated source, continuity/scalar-variance/transport.md, section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function FixedCenter.Large.Wick

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {g : V → (V → ℝ) → ℝ}

/-- The integrand of the first step. -/
def rate (J : V → V → ℝ) (g : V → (V → ℝ) → ℝ) (i : V) (a : V → ℝ) : ℝ :=
  g i a + ∑ x, J i x * path J g x a

theorem continuous_rate (hg : ∀ i, Continuous (g i)) (i : V) : Continuous (rate J g i) :=
  (hg i).add (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_path hg x))

theorem path_eq_flux (hg : ∀ i, Continuous (g i)) (i : V) (a : V → ℝ) :
    path J g i a = a i * flux i (rate J g i) a := congrFun (path_eq hg i) a

/-- The derivative of the path which starts at `k` in its own amplitude. -/
def ownSlope (J : V → V → ℝ) (g : V → (V → ℝ) → ℝ) (k : V) (a : V → ℝ) : ℝ :=
  flux k (rate J g k) a + a k * rate J g k a

/-- The partial derivative of a source. -/
def sourceSlope (g : V → (V → ℝ) → ℝ) (k i : V) (a : V → ℝ) : ℝ :=
  fderiv ℝ (g i) a (Pi.single k 1)

/-- The source of the differentiated paths. -/
def slopeSource (J : V → V → ℝ) (g : V → (V → ℝ) → ℝ) (k i : V) (a : V → ℝ) : ℝ :=
  if i = k then 0 else sourceSlope g k i a + J i k * ownSlope J g k a

/-- The couplings between sites different from `k`. -/
def avoid (J : V → V → ℝ) (k i x : V) : ℝ := if i = k ∨ x = k then 0 else J i x

/-- The derivative of the open path in the amplitude at `k`. -/
def pathSlope (J : V → V → ℝ) (g : V → (V → ℝ) → ℝ) (k i : V) (a : V → ℝ) : ℝ :=
  if i = k then ownSlope J g k a else path (avoid J k) (slopeSource J g k) i a

theorem continuous_ownSlope (hg : ∀ i, Continuous (g i)) (k : V) : Continuous (ownSlope J g k) :=
  (continuous_flux k (continuous_rate hg k)).add
    ((continuous_apply k).mul (continuous_rate hg k))

theorem continuous_sourceSlope (hg : ∀ i, ContDiff ℝ 1 (g i)) (k i : V) :
    Continuous (sourceSlope g k i) := (contDiff_partial (n := 0) (hg i) k).continuous

theorem continuous_slopeSource (hg : ∀ i, ContDiff ℝ 1 (g i)) (k i : V) :
    Continuous (slopeSource J g k i) := by
  unfold slopeSource
  split_ifs
  exacts [continuous_const, (continuous_sourceSlope hg k i).add
    (continuous_const.mul (continuous_ownSlope (fun i => (hg i).continuous) k))]

theorem continuous_pathSlope (hg : ∀ i, ContDiff ℝ 1 (g i)) (k i : V) :
    Continuous (pathSlope J g k i) := by
  unfold pathSlope
  split_ifs
  exacts [continuous_ownSlope (fun i => (hg i).continuous) k,
    continuous_path (continuous_slopeSource hg k) i]

/-- The equation of the differentiated paths away from the site `k`. -/
theorem pathSlope_eq (hg : ∀ i, ContDiff ℝ 1 (g i)) {k i : V} (hik : i ≠ k) (a : V → ℝ) :
    pathSlope J g k i a =
      sweep i (fun a => sourceSlope g k i a + ∑ x, J i x * pathSlope J g k x a) a := by
  have h := congrFun (path_eq (J := avoid J k) (continuous_slopeSource (J := J) hg k) i) a
  rw [pathSlope, ite_eq_right hik, h]
  congr 1
  funext b
  rw [slopeSource, ite_eq_right hik, add_assoc]
  congr 1
  rw [← Finset.add_sum_erase _ (fun x => J i x * pathSlope J g k x b) (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun x => avoid J k i x * _) (Finset.mem_univ k)]
  have e1 : avoid J k i k = 0 := by simp [avoid]
  have e2 : pathSlope J g k k b = ownSlope J g k b := by simp [pathSlope]
  rw [e1, e2, zero_mul, zero_add]
  refine congrArg _ (Finset.sum_congr rfl fun x hx => ?_)
  have hxk := Finset.ne_of_mem_erase hx
  simp [avoid, pathSlope, hik, hxk]

theorem hasDerivAt_own (hg : ∀ i, Continuous (g i)) (k : V) (a : V → ℝ) :
    HasDerivAt (fun t => path J g k (update a k t)) (ownSlope J g k a) (a k) := by
  have h1 := hasDerivAt_flux k (continuous_rate (J := J) hg k) a (a k)
  have h2 := (hasDerivAt_id' (a k)).mul h1
  rw [update_eq_self, one_mul] at h2
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change path J g k (update a k t) = t * flux k (rate J g k) (update a k t)
  rw [path_eq_flux hg, update_self]

/-- The integrated derivative is again the path series. -/
theorem path_eq_integral (hg : ∀ i, ContDiff ℝ 1 (g i)) (k i : V) (a : V → ℝ) :
    path J g i a = path J g i (update a k 0) + flux k (pathSlope J g k i) a := by
  have hg0 (i) := (hg i).continuous
  let d (i : V) (a : V → ℝ) : ℝ :=
    path J g i a - (path J g i (update a k 0) + flux k (pathSlope J g k i) a)
  have cu : Continuous fun a : V → ℝ => update a k 0 := continuous_id.update k continuous_const
  have cp (i) := continuous_path (J := J) hg0 i
  have cs (i) := continuous_pathSlope (J := J) hg k i
  have hd (i) : Continuous (d i) :=
    (cp i).sub (((cp i).comp cu).add (continuous_flux k (cs i)))
  have hk (a) : d k a = 0 := by
    have h := eq_flux_partial (continuous_ownSlope (J := J) hg0 k) k (hasDerivAt_own hg0 k) a
    have e : pathSlope J g k k = ownSlope J g k := funext fun b => by simp [pathSlope]
    simp only [d, e]
    linarith only [h]
  have hi (i : V) (hik : i ≠ k) (a : V → ℝ) : d i a = sweep i (fun a => ∑ x, J i x * d x a) a := by
    have c1 : Continuous fun a => sourceSlope g k i a + ∑ x, J i x * pathSlope J g k x a :=
      (continuous_sourceSlope hg k i).add
        (continuous_finsetSum _ fun x _ => continuous_const.mul (cs x))
    have e1 : flux k (pathSlope J g k i) a = sweep i (flux k fun a =>
        sourceSlope g k i a + ∑ x, J i x * pathSlope J g k x a) a := by
      rw [show pathSlope J g k i = _ from funext (pathSlope_eq hg hik), flux_sweep hik c1]
    have e2 : path J g i (update a k 0) =
        sweep i (fun a => rate J g i (update a k 0)) a := by
      rw [show path J g i = _ from path_eq hg0 i, sweep, sweep, update_of_ne hik]
      simp only [update_comm hik]
      rfl
    have c2 := continuous_rate (J := J) hg0 i
    have c3 := continuous_flux k c1
    have e3 : path J g i a = sweep i (rate J g i) a := congrFun (path_eq hg0 i) a
    have e4 : rate J g i = fun a => (rate J g i (update a k 0) + flux k (fun a =>
        sourceSlope g k i a + ∑ x, J i x * pathSlope J g k x a) a) + ∑ x, J i x * d x a := by
      funext b
      have q1 := flux_add k (continuous_sourceSlope hg k i) (g := fun a =>
        ∑ x, J i x * pathSlope J g k x a)
        (continuous_finsetSum _ fun x _ => continuous_const.mul (cs x)) b
      have q2 := flux_sum k Finset.univ (f := fun x a => J i x * pathSlope J g k x a)
        (fun x => continuous_const.mul (cs x)) b
      rw [q1, q2]
      simp only [flux_const_mul]
      have h1 := eq_flux_partial (continuous_sourceSlope hg k i) k (hasDerivAt_partial (hg i) k) b
      simp only [rate, d, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [h1]
      ring
    have c4 : Continuous fun a => ∑ x, J i x * d x a :=
      continuous_finsetSum _ fun x _ => continuous_const.mul (hd x)
    have e5 := congrFun (sweep_add i (f := fun a => rate J g i (update a k 0) + flux k (fun a =>
      sourceSlope g k i a + ∑ x, J i x * pathSlope J g k x a) a) ((c2.comp cu).add c3) c4) a
    have e6 := congrFun (sweep_add i (f := fun a => rate J g i (update a k 0)) (c2.comp cu) c3) a
    have e7 : d i a = path J g i a - (path J g i (update a k 0) + flux k (pathSlope J g k i) a) :=
      rfl
    rw [e7, e3, e1, e2]
    nth_rw 1 [e4]
    rw [e5, e6]
    ring
  have hz := path_unique (J := avoid J k) (g := fun _ _ => 0) (f := d) (fun _ => continuous_const)
    hd (fun i => ?_) i
  · have h0 : path (avoid J k) (fun _ _ => 0) i = fun _ => 0 :=
      (path_unique (J := avoid J k) (g := fun _ _ => 0) (f := fun _ _ => 0)
        (fun _ => continuous_const) (fun _ => continuous_const)
        (fun i => by simpa using (sweep_zero i).symm) i).symm
    have := congrFun (hz.trans h0) a
    simp only [d] at this
    linarith only [this]
  · funext a
    by_cases h : i = k
    · subst h
      rw [hk]
      simp [avoid, sweep]
    · rw [hi i h a]
      congr 1
      funext b
      rw [zero_add]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = k
      · subst hx
        rw [hk, mul_zero, mul_zero]
      · simp [avoid, h, hx]

/-- The derivative of the open path series in one amplitude. -/
theorem hasDerivAt_path (hg : ∀ i, ContDiff ℝ 1 (g i)) (k i : V) (a : V → ℝ) :
    HasDerivAt (fun t => path J g i (update a k t)) (pathSlope J g k i a) (a k) := by
  have h1 := hasDerivAt_flux k (continuous_pathSlope (J := J) hg k i) a (a k)
  rw [update_eq_self] at h1
  refine (h1.const_add (path J g i (update a k 0))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_)
  change path J g i (update a k t) = _
  rw [path_eq_integral hg k i (update a k t), update_idem]

/-- The open path series is as smooth as its source. -/
theorem contDiff_path {n : ℕ} : ∀ {J : V → V → ℝ} {g : V → (V → ℝ) → ℝ},
    (∀ i, ContDiff ℝ n (g i)) → ∀ i, ContDiff ℝ n (path J g i) := by
  induction n with
  | zero =>
    intro J g hg i
    exact contDiff_zero.mpr (continuous_path (fun i => (hg i).continuous) i)
  | succ n ih =>
    intro J g hg i
    have hg' (i) : ContDiff ℝ n (g i) := (hg i).of_le (by exact_mod_cast n.le_succ)
    have hg1 (i) : ContDiff ℝ 1 (g i) := (hg i).of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have hr (k) : ContDiff ℝ n (rate J g k) :=
      (hg' k).add (ContDiff.sum fun x _ => contDiff_const.mul (ih hg' x))
    have hk (k : V) : ContDiff ℝ n fun a : V → ℝ => a k :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) k).contDiff
    have ho (k) : ContDiff ℝ n (ownSlope J g k) := (contDiff_flux k (hr k)).add ((hk k).mul (hr k))
    refine contDiff_succ_of_partial (D := fun k => pathSlope J g k i)
      (fun k a => hasDerivAt_path hg1 k i a) fun k => ?_
    unfold pathSlope
    split_ifs
    · exact ho k
    · refine ih (fun x => ?_) i
      unfold slopeSource
      split_ifs
      · exact contDiff_const
      · exact (contDiff_partial (hg x) k).add (contDiff_const.mul (ho k))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
