module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Exponential.Definition

/-! # Prediction on all walls at fixed relative distance

Read the true lattice vector at its original physical spacing, but
condition at the integer radius of the new wall. The change of units
has power four. At a peak the exponential comparison costs at most
one more inverse power of the relative radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate Selection.Observation.Estimate.Discrete
open Speed (spacing error exponential)
open scoped Topology

variable {V : ℝ → Raw} {t s t₀ α κ ξ β ν R r K : ℝ} {N : ℕ}

theorem read_at (V : Raw) (t s : ℝ) (j : Fin 3) :
    prediction (vector (spacing t) V j) (terminal s) ≤
      Real.exp (t-s)^4 * price V s := by
  have he : vector (spacing t) V j = Real.exp (t-s)^4 • vector (spacing s) V j := by
    rw [vector,vector,smul_smul]
    simp only [spacing,Real.exp_neg,inv_inv,Real.exp_sub,div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 4 (Real.exp_pos s).ne')]
  rw [he,prediction_smul,abs_of_pos (pow_pos (Real.exp_pos _) 4)]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun j => prediction (vector (spacing s) V j) (terminal s))
    (fun _ _ => prediction_nonneg ..) (Finset.mem_univ j)) (by positivity)

/-- Compare the two raw tables simultaneously throughout the window. -/
theorem physical_window (hα : 0 < α) (hκ : 0 < κ) (hβ : 0 < β) (hβξ : β < ξ)
    (hξ : ξ < 1) (hδ : ξ < 1/200 * (α/20) * κ)
    (hc : Ward.ChangeBound V t₀ α κ ξ)
    (hb : ∀ s ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => V s σ i j)) (R : ℝ) :
    ∀ᶠ t in atTop, ∀ s, |s-t| ≤ R → ∀ j : Fin 3,
      prediction (vector (spacing t) (V t) j) (terminal s) ≤
        Real.exp (t-s)^4 * (Discrete.signal V s + error β t) := by
  filter_upwards [change_on_window hα hκ hβ hβξ hξ hδ hc R,
    eventually_ge_atTop (t₀ + R)] with t ht hs s hw j
  have hs' : t₀ ≤ s := by linarith only [(abs_le.mp hw).1,hs]
  refine (read_at _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (price_le (fun i j => (hb t (by linarith only [hs,abs_nonneg (s-t),hw]) i j).1)
    (hb s hs') s).trans (add_le_add le_rfl (ht s hs' hw))

private theorem rounded_ratio (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∀ᶠ t in atTop, ∀ N : ℕ, initial r t ≤ N → N ≤ terminal t →
      Real.log (N:ℝ) ≤ t ∧ Real.exp (t - Real.log (N:ℝ)) ≤ (21/20)/r := by
  filter_upwards [(tendsto_initial hr).eventually_ge_atTop 40] with t hi N hl hu
  have hn : 40 ≤ N := hi.trans hl
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hn' : (N:ℝ) ≤ Real.exp t :=
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (Real.exp_pos _).le)
  refine ⟨(Real.log_le_iff_le_exp hp).mpr hn',?_⟩
  rw [Real.exp_sub,Real.exp_log hp,div_le_div_iff₀ hp hr]
  have hw : Real.exp t < (terminal t:ℝ)+1 := Nat.lt_floor_add_one _
  have hs : r * terminal t < (N:ℝ)+1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add_left (Nat.cast_le.mpr hl) _)
  have hN : 40 ≤ (N:ℝ) := by exact_mod_cast hn
  linarith only [hs,mul_lt_mul_of_pos_right hw hr,hN,hr₁]

/-- Compare all original wall readings in a compact interval of
radius ratios, including the integer-rounded lower endpoint. -/
theorem price_on_ratio (hα : 0 < α) (hκ : 0 < κ) (hβ : 0 < β) (hβξ : β < ξ)
    (hξ : ξ < 1) (hδ : ξ < 1/200 * (α/20) * κ)
    (hc : Ward.ChangeBound V t₀ α κ ξ)
    (hb : ∀ s ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => V s σ i j)) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∀ᶠ t in atTop, ∀ N : ℕ, initial r t ≤ N → N ≤ terminal t →
      t₀ ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ t ∧
      Real.exp (t - Real.log (N:ℝ)) ≤ (21/20)/r ∧
      ∀ j : Fin 3, prediction (vector (spacing t) (V t) j) N ≤
        ((21/20)/r)^4 * (Discrete.signal V (Real.log (N:ℝ)) + error β t) := by
  let L := Real.log ((21/20)/r)
  filter_upwards [rounded_ratio hr hr₁, physical_window hα hκ hβ hβξ hξ hδ hc hb L,
    eventually_ge_atTop (t₀ + L), (tendsto_initial hr).eventually_ge_atTop 1]
    with t ht hw hl hi N hn hn'
  obtain ⟨he,hq⟩ := ht N hn hn'
  have hl' : t - Real.log (N:ℝ) ≤ L :=
    (Real.le_log_iff_exp_le (by positivity : (0:ℝ) < (21/20)/r)).mpr hq
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (hi.trans hn)
  refine ⟨by linarith only [hl',hl],he,hq,fun j => ?_⟩
  have hs : |Real.log (N:ℝ)-t| ≤ L := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
    exact hl'
  have hv := hw _ hs j
  rw [terminal,Real.exp_log hN,Nat.floor_natCast] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hq _)
    (add_nonneg (signal_nonneg _ _) (Speed.error_pos _ _).le))

/-- The exponent five pays only for the change of physical units and
the peak envelope. There is no tensor norm or spectral input. -/
theorem peak_price (hα : 0 < α) (hκ : 0 < κ) (hβ : 0 < β) (hβξ : β < ξ)
    (hξ : ξ < 1) (hδ : ξ < 1/200 * (α/20) * κ)
    (hc : Ward.ChangeBound V t₀ α κ ξ)
    (hb : ∀ s ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => V s σ i j))
    (hK : ∀ s ≥ t₀, Discrete.signal V s ≤ K)
    (hr : 0 < r) (hr₁ : r ≤ 1/4) :
    ∀ᶠ t in atTop, ∀ N : ℕ, initial r t ≤ N → N ≤ terminal t →
      ∀ (ν A : ℝ), 0 < ν → ν ≤ 1 →
      exponential (Discrete.signal V) t₀ ν t ≤ 2 * A → error β t ≤ A →
      ∀ j : Fin 3, prediction (vector (spacing t) (V t) j) N ≤
        3 * A / r ^ 5 := by
  filter_upwards [price_on_ratio hα hκ hβ hβξ hξ hδ hc hb hr (hr₁.trans (by norm_num))]
    with t ht N hlo hhi ν A hν hu hpeak he j
  obtain ⟨hs,hs',hq,hw⟩ := ht N hlo hhi
  have ha := (Speed.error_pos _ _).trans_le he
  let s := Real.log (N:ℝ)
  have hz : s ≤ t := hs'
  have hread := Speed.le_exponential hν.le (b := Discrete.signal V)
    (fun t _ => signal_nonneg _ _) hK t hs
  have hfactor : Real.exp (ν * |s-t|) ≤ (21/20)/r := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hq
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hz)]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hz) hu
  have hd : Discrete.signal V s ≤ (21/20)/r * (2*A) := by
    have hl := mul_le_mul_of_nonneg_left (hread.trans hpeak)
      (Real.exp_pos (ν * |s-t|)).le
    rw [← mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_mul] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right hfactor (by positivity))
  refine (hw j).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hd he)
    (by positivity : (0:ℝ) ≤ ((21/20)/r)^4)).trans ?_
  field_simp
  linarith only [hr₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
