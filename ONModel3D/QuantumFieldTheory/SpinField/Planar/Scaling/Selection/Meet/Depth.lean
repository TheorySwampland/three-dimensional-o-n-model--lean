module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Multiplier

/-! Selecting a graph cutoff, an intermediate degree, a common depth and a
final order, in that order, for the raw table estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

variable {ι E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {l : Filter ι}
    {y : ι → E} {a w : ι → ℝ} {k N M R b m : ℕ}
    {raw p q : ι → FormalMultilinearSeries ℝ E T} {Z : ι → T}
    {cut : ℕ → ι → T →L[ℝ] T} {layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T}

/-- At common depth, arbitrarily high fixed coefficients have the same
polynomial loss in the radius. The degree may affect the constant. -/
def Coarse (l : Filter ι) (a : ι → ℝ) (b : ℕ)
    (p : ι → FormalMultilinearSeries ℝ E T) : Prop :=
  ∀ i, ∃ C > (0:ℝ), ∀ᶠ s in l, ‖p s i‖ * a s ^ b ≤ C

theorem Coarse.tail (hc : Coarse l a b p) (ha : ∀ᶠ s in l, ‖y s‖ ≤ a s ∧ a s ≤ 1)
    (hk : b + R ≤ k + 1) (hm : k ≤ m) :
    (fun s => jet p m y s - jet p k y s) =O[l] fun s => a s ^ R := by
  have htail (i : ℕ) (hi : i ∈ Ico (k+1) (m+1)) : term p i y =O[l] fun s => a s ^ R := by
    obtain ⟨C, _, hC⟩ := hc i
    apply IsBigO.of_bound C
    filter_upwards [ha, hC] with s hs he
    have h₀ := (norm_nonneg _).trans hs.1
    rw [Real.norm_of_nonneg (pow_nonneg h₀ R)]
    have hpow := (pow_le_pow_left₀ (norm_nonneg _) hs.1 i).trans
      (pow_le_pow_of_le_one h₀ hs.2 (hk.trans (mem_Ico.mp hi).1))
    rw [pow_add] at hpow
    refine (term_bound p i y s).trans ((mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (pow_nonneg h₀ R)
  refine (IsBigO.fun_sum (A := fun i => term p i y) htail).congr_left fun s => ?_
  exact sum_Ico_eq_sub (fun i => term p i y s) (Nat.succ_le_succ hm)

/-- Restricted table coefficients obtained by cutting on the output side. -/
def restrict (L : ι → T →L[ℝ] T) (p : ι → FormalMultilinearSeries ℝ E T) (s : ι) :=
  (L s).compFormalMultilinearSeries (p s)

theorem jet_restrict (L : ι → T →L[ℝ] T) (p : ι → FormalMultilinearSeries ℝ E T)
    (k : ℕ) (y : ι → E) (s : ι) :
    jet (restrict L p) k y s = L s (jet p k y s) := by
  simp only [jet_eq_sum, map_sum, term, restrict,
    ContinuousLinearMap.compFormalMultilinearSeries_apply']

/-- Propagate all the coefficient comparisons needed at a previously
selected finite cutoff. -/
theorem jet_of_coeff (hy : Tendsto y l (𝓝 0))
    (hc : ∀ i ∈ range (k+1), (fun s => p s i - q s i) =O[l] a) :
    (fun s => jet p k y s - jet q k y s) =O[l] a := by
  simp only [jet_eq_sum, ← sum_sub_distrib]
  apply IsBigO.fun_sum (A := fun i s => term p i y s - term q i y s)
  intro i hi
  refine IsBigO.trans (g := fun s => p s i - q s i) ?_ (hc i hi)
  apply IsBigO.of_bound'
  filter_upwards [hy.norm.eventually_le_const (show ‖(0:E)‖ < 1 by simp)] with s hs
  have he := term_bound (fun t => p t - q t) i y s
  exact he.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hs))

/-- Here B bounds graph complexity in units of the logarithmic window,
and D is the multiple used for the depth. Coarse bounds must lose the same
power independently of D and degree. Refinement need only hold degree by
degree for sufficiently large D. -/
structure Depth (l : Filter ι) (a : ι → ℝ)
    (raw : ι → FormalMultilinearSeries ℝ E T) (Z : ι → T)
    (cut : ℕ → ι → T →L[ℝ] T) (layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T) : Prop where
  bounded : BoundedCoeff l raw
  continuous : ∀ B, cut B =O[l] fun _ => (1:ℝ)
  stationary : ∀ R : ℕ, ∀ᶠ B in atTop,
    (fun s => cut B s (Z s) - Z s) =O[l] fun s => a s ^ R
  exterior : ∀ (i R : ℕ), ∀ᶠ B in atTop,
    (fun s => restrict (cut B) raw s i - raw s i) =O[l] fun s => a s ^ R
  coarse : ∀ B, ∃ b, ∀ᶠ D in atTop, Coarse l a b (layer B D)
  refine : ∀ (B i R : ℕ), ∀ᶠ D in atTop,
    (fun s => layer B D s i - restrict (cut B) raw s i) =O[l] fun s => a s ^ R

/-- Common-depth substitution is required only on the retained graphs,
at arbitrary precision after paying the weights. -/
def Substitution (l : Filter ι) (y : ι → E) (a : ι → ℝ) (Z : ι → T)
    (cut : ℕ → ι → T →L[ℝ] T) (layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T) : Prop :=
  ∀ (B R : ℕ), ∀ᶠ D in atTop, ∀ᶠ m in atTop,
    (fun s => jet (layer B D) m y s - cut B s (Z s)) =O[l] fun s => a s ^ R

/-- First choose an intermediate degree from the coarse loss. Next choose
a depth valid for this finite list of degrees, and only then choose the
high truncation order needed by the substitution. -/
theorem Depth.interior (d : Depth l a raw Z cut layer)
    (sub : Substitution l y a Z cut layer) (hy : Tendsto y l (𝓝 0))
    (ha : ∀ᶠ s in l, ‖y s‖ ≤ a s ∧ a s ≤ 1) (B R k : ℕ) :
    ∃ j ≥ k, (fun s => cut B s (jet raw j y s) - cut B s (Z s)) =O[l]
      fun s => a s ^ R := by
  obtain ⟨b, hb⟩ := d.coarse B
  let j := k + (b + R)
  have href : ∀ᶠ D in atTop, ∀ i ∈ range (j+1),
      (fun s => layer B D s i - restrict (cut B) raw s i) =O[l] fun s => a s ^ R :=
    (eventually_all_finset _).mpr fun i _ => d.refine B i R
  obtain ⟨D, hc, hd, hm⟩ := (hb.and (href.and (sub B R))).exists
  obtain ⟨m, hjm, hs⟩ := ((eventually_ge_atTop j).and hm).exists
  have ht := hc.tail ha (R := R) (by unfold j; omega) hjm
  have hr := jet_of_coeff (p := layer B D) (q := restrict (cut B) raw) hy hd
  refine ⟨j, Nat.le_add_right _ _, ((hs.sub ht).sub hr).congr_left fun s => ?_⟩
  rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, jet_restrict]

/-- A fixed table weight with a reserve on each of the requested degrees
suffices. There is no uniform-in-degree refinement assumption. -/
theorem Depth.evaluate (d : Depth l (scale y w M) raw Z cut layer)
    (sub : Substitution l y (scale y w M) Z cut layer)
    (h : Small l y w) (hM : N ≤ M) (hN : 0 < N) (k : ℕ) :
    (fun s => jet raw k y s - Z s) =O[l] error y w k N := by
  let R := k + N + 3
  have hR := h.scale_power hM (show k < R by unfold R; omega)
  have ha : ∀ᶠ s in l, ‖y s‖ ≤ scale y w M s ∧ scale y w M s ≤ 1 := by
    filter_upwards [h.nonneg, (h.scale_zero (hN.trans_le hM)).eventually_le_const
      zero_lt_one] with s hw hs
    exact ⟨le_add_of_nonneg_right (pow_nonneg hw _), hs⟩
  have hext : ∀ᶠ B in atTop, ∀ i ∈ range (k+1),
      (fun s => restrict (cut B) raw s i - raw s i) =O[l] fun s => scale y w M s ^ R :=
    (eventually_all_finset _).mpr fun i _ => d.exterior i R
  obtain ⟨B, hZ, he⟩ := ((d.stationary R).and hext).exists
  obtain ⟨j, hj, hinner⟩ := d.interior sub h.displacement ha B R k
  have ht := (d.bounded.tail h.displacement hj).trans (h.power k N)
  have hm := apply_bound (d.continuous B) ht
  simp only [one_mul, map_sub] at hm
  have he' := (jet_of_coeff (p := restrict (cut B) raw) (q := raw)
    h.displacement he).trans hR
  have hb := (((hinner.trans hR).sub hm).add (hZ.trans hR)).sub he'
  refine hb.congr_left fun s => ?_
  rw [sub_sub_sub_cancel_left, sub_add_sub_cancel, jet_restrict, sub_sub_sub_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
